cmake_minimum_required(VERSION 3.28)
project(vigil_slang_config LANGUAGES CXX)

# Cargo's profile must not select the Slang object layout.
if(NOT CMAKE_BUILD_TYPE STREQUAL "Release")
    message(FATAL_ERROR "Vigil requires the Release Slang ABI")
endif()
find_package(slang 12.1...<12.2 CONFIG REQUIRED
    PATHS "${VIGIL_SLANG_ROOT}/lib/cmake/slang" NO_DEFAULT_PATH)
get_target_property(configs slang::slang IMPORTED_CONFIGURATIONS)
if(NOT "RELEASE" IN_LIST configs)
    message(FATAL_ERROR "Vigil requires an installed Release Slang library; Debug-only or unclassified installations are not supported")
endif()
get_target_property(release_location slang::slang IMPORTED_LOCATION_RELEASE)
get_target_property(release_mapping slang::slang MAP_IMPORTED_CONFIG_RELEASE)
if(NOT release_location OR (release_mapping AND NOT release_mapping STREQUAL "Release"
        AND NOT release_mapping STREQUAL "RELEASE"))
    message(FATAL_ERROR "Slang must provide a Release artifact without configuration fallback")
endif()

# Evaluate transitive usage requirements in a consumer context. cxx-build
# compiles the bridge with these requirements; this target is not built.
add_library(vigil_slang_config OBJECT probe.cpp)
target_link_libraries(vigil_slang_config PRIVATE slang::slang)
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/definitions.txt"
    CONTENT "$<JOIN:$<TARGET_PROPERTY:vigil_slang_config,COMPILE_DEFINITIONS>,\n>\n"
    TARGET vigil_slang_config)
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/includes.txt"
    CONTENT "$<JOIN:$<TARGET_PROPERTY:vigil_slang_config,INCLUDE_DIRECTORIES>,\n>\n"
    TARGET vigil_slang_config)
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/options.txt"
    CONTENT "$<JOIN:$<TARGET_PROPERTY:vigil_slang_config,COMPILE_OPTIONS>,\n>\n"
    TARGET vigil_slang_config)

# Export the link closure, not a guessed library basename. Refuse requirements
# that cannot be represented faithfully by this Cargo adapter.
function(collect_links item)
    if(TARGET "${item}")
        get_target_property(kind "${item}" TYPE)
        if(NOT kind STREQUAL "INTERFACE_LIBRARY")
            get_target_property(location "${item}" IMPORTED_LOCATION_RELEASE)
            if(NOT location)
                get_target_property(location "${item}" IMPORTED_LOCATION_NOCONFIG)
            endif()
            if(NOT location)
                get_target_property(location "${item}" IMPORTED_LOCATION)
            endif()
            if(NOT location OR NOT EXISTS "${location}")
                message(FATAL_ERROR "No Release-compatible library location for ${item}")
            endif()
            if(kind STREQUAL "SHARED_LIBRARY")
                set(link_kind dylib)
            elseif(kind STREQUAL "STATIC_LIBRARY")
                set(link_kind static)
            else()
                message(FATAL_ERROR "Unsupported Slang dependency type: ${kind}")
            endif()
            set_property(GLOBAL APPEND PROPERTY native_links "${link_kind}|${location}")
        endif()
        get_target_property(dependencies "${item}" INTERFACE_LINK_LIBRARIES)
        if(dependencies)
            foreach(dependency IN LISTS dependencies)
                collect_links("${dependency}")
            endforeach()
        endif()
        get_target_property(options "${item}" INTERFACE_LINK_OPTIONS)
        if(options)
            message(FATAL_ERROR "Unsupported Slang link options: ${options}")
        endif()
    elseif(item MATCHES "^\\$<LINK_ONLY:([^<>]+)>$")
        collect_links("${CMAKE_MATCH_1}")
    elseif(item MATCHES "^-l([A-Za-z0-9_+.-]+)$")
        set_property(GLOBAL APPEND PROPERTY native_links "system|${CMAKE_MATCH_1}")
    elseif(item MATCHES "^[A-Za-z0-9_+.-]+$")
        set_property(GLOBAL APPEND PROPERTY native_links "system|${item}")
    else()
        message(FATAL_ERROR "Unsupported Slang link dependency: ${item}")
    endif()
endfunction()
collect_links(slang::slang)
get_property(native_links GLOBAL PROPERTY native_links)
string(REPLACE ";" "\n" native_links "${native_links}")
file(WRITE "${CMAKE_BINARY_DIR}/links.txt" "${native_links}\n")
