# OpenTitan Formal Benchmarks

Upstream: <https://github.com/lowRISC/opentitan>, revision
`a78922f14a8cc20c7ee569f322a04626f2ac6127` (`Earlgrey-PROD-M6`).
See `upstream/LICENSE` and `../source-closure.lock.json`.

The focused upstream snapshot supplies 20 assertion targets. Two additional
descriptors select the local PPC arbiter variant and LFSR recurrence property.
Their input lists and assumptions are recorded in the corresponding
`../cases/LIV-*/case.json` files.

`compile-support/local/` contains the auxiliary modules required by the local
PPC variant. Their revisions and hashes are recorded in `../sources.lock.json`.
Other upstream tasks can require generated SoC packages, external primitives,
or formal-testbench hierarchy that is not present in this focused snapshot.

The upstream JasperGold and VC Formal drivers require commercial installations.
The snapshot does not provide per-property proof logs; configured tasks are not
reported as proven. The LFSR recurrence harness remains incomplete.

```sh
python3 benchmark/Liveness/tools/check_case.py --list opentitan-fpv
```
