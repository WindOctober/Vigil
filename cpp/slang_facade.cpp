#include "vigil/src/ffi.rs.h"

#include <cstdint>
#include <string>
#include <vector>

#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/driver/Driver.h"
#include "slang/util/VersionInfo.h"

namespace vigil::frontend {

FrontendResult compile(const CompileRequest& request) {
    slang::driver::Driver driver;
    driver.addStandardArgs();
    driver.setTerminalColorsEnabled(false);

    std::vector<std::string> arguments;
    arguments.emplace_back("vigil-slang-ffi");
    arguments.emplace_back("--std");
    arguments.emplace_back("1800-2023");
    for (const auto& include : request.include_dirs) {
        arguments.emplace_back("-I");
        arguments.emplace_back(include.data(), include.size());
    }
    for (const auto& define : request.defines) {
        arguments.emplace_back("-D");
        arguments.emplace_back(define.data(), define.size());
    }
    for (const auto& top : request.top_modules) {
        arguments.emplace_back("--top");
        arguments.emplace_back(top.data(), top.size());
    }
    for (const auto& source : request.source_files)
        arguments.emplace_back(source.data(), source.size());

    std::vector<const char*> argv;
    argv.reserve(arguments.size());
    for (const auto& argument : arguments)
        argv.push_back(argument.c_str());

    FrontendResult result{};
    result.slang_version = rust::String(slang::VersionInfo::getVersionString());

    if (!driver.parseCommandLine(static_cast<int>(argv.size()), argv.data())) {
        result.diagnostics.push_back("Slang rejected the compile request.");
        return result;
    }
    if (!driver.processOptions()) {
        result.diagnostics.push_back("Slang rejected one or more compile options.");
        return result;
    }

    const bool parsed = driver.parseAllSources();
    auto compilation = driver.createCompilation();
    if (!compilation) {
        result.diagnostics.push_back("Slang did not create a compilation.");
        return result;
    }

    result.top_instance_count = static_cast<uint32_t>(compilation->getRoot().topInstances.size());
    for (const auto& diagnostic : compilation->getAllDiagnostics()) {
        result.diagnostics.push_back(driver.diagEngine.formatMessage(diagnostic));
    }
    bool has_error = !parsed;
    for (const auto& diagnostic : compilation->getAllDiagnostics()) {
        const auto severity = driver.diagEngine.getSeverity(diagnostic.code, diagnostic.location);
        has_error = has_error || severity == slang::DiagnosticSeverity::Error ||
                    severity == slang::DiagnosticSeverity::Fatal;
    }
    result.ok = !has_error;
    return result;
}

} // namespace vigil::frontend
