# QArena World-Record Sprint (`2026-12-01` to `2026-12-02`)

Constructive, verifier-gated quantum computing, fault-tolerant circuit synthesis, quantum error correction, and quantum chemistry world records achieved live on [QArena](https://qarena.ai) under account `christopherhamilton_r` during a single 2h 44m sprint (`2026-12-01 22:14 ET` to `2026-12-02 00:58 ET`).

> **Live Leaderboard Audit (`2026-12-02T05:58:32Z`):** **112 live Rank `#1` ranked world records held** across **44 distinct QArena boards** (`112` server-accepted ranked submissions, **0 rejections**, **0 displaced**). Every artifact passed QArena's official deterministic local verifier before upload, carries `CC-BY-4.0` licensing, and records explicit `X-QArena-Builds-On` attribution for every derivative of a `CC-BY-4.0` or `Apache-2.0` incumbent. Zero debug cells are counted, and zero artifacts were derived from `NOASSERTION` submissions.

## Sprint Totals

| Metric | Live-Verified Value |
|---|---:|
| Live Rank `#1` ranked cells held | **112** / 112 |
| Distinct QArena boards with new world records | **44** |
| Server-accepted ranked submissions | **112** |
| Server rejections | **0** |
| Winning artifacts embedded in this repo (<= 5 MiB, SHA-256 matched) | **108** |
| Large artifacts (> 5 MiB, canonical QArena URL + SHA-256 in `records.json`) | **4** |

## Selected Headline Breakthroughs

- **`hamevo` (Certified Hamiltonian Evolution):** `hev-hub8` reduced from `8,366` to **`480` rotations (-94.3%)** and `hev-heis8` from `12,683` to **`6,035` rotations (-52.4%)**, both independently synthesized from scratch with exact Arb/integer error certificates (`<= 10^-3`).
- **`erasure` (Quantum Erasure Code Discovery):** Independently discovered a `[[20, 4, 6]]` GF(4)-linear Hermitian self-orthogonal code (`em-20-4-p10`) beating `lit-grassl-20-4-6` from scratch with **-4.85% lower exact logical erasure loss** (`229,366` correctable erasure patterns out of `2^20`, including `130` weight-9 and `1` weight-10 patterns).
- **`qcells` (Exact-Certified Quantum Codes):** Independent exact-certified codes sweeping all 3 ranked cells, highlighted by `bilayer-w8` (`[[184, 50, 10]]`, score **`12 -> 27.174`**) and beating `lit-steane-qrm` on `single-w8` (`[[32, 14, 4]]`, `6 -> 7`).
- **`chemcx` (Quantum Chemistry CNOT Synthesis):** `h6-r150` cut from `548` to **`206` CX (-62.4%)** and `h4-r150` from `15` to **`14` CX** from scratch.
- **`asin` & `intsqrt` (Fault-Tolerant Arithmetic):** `asin-hhl21` cut from `2,500` to **`1,548` CCX (-38.1%)**, `asin-hhl21-mx` from `1,252` to **`821` CCX (-34.4%)**, `isqrt-n16-a16-mx` from `69` to **`37` CCX (-46.4%)**, and `isqrt-n20-a20-mx` from `88` to **`59` CCX (-33.0%)**.
- **`tcount` & `andcount` (GF(2^m) Field Multipliers):** Genus-five algebraic-geometry constructions slashed T-count on `mult-163` (`4,189 -> 4,133`), `mult-233` (`6,169 -> 6,091`), and `mult-283` (`7,629 -> 7,529`, `-100` T-gates), alongside `3/3` XOR reductions on `andcount`.
- **`energy` (Exact J1-J2 Ground-State Lower Bounds):** 3/3 independent exact sum-of-squares certificates improving `j1j2-8x8-half` (`+4,052` ticks), `j1j2-10x10-half` (`+3,184` ticks), and `j1j2-10x10-11of20` (`+2,937` ticks).
- **`ftprep`, `catldpc`, `catldpck`, `distill`, `bicycle`, `mlnand`, `stackwire`, `magicprep`:** Broad fault-tolerant QEC gains including `ftprep/color37-t3` (`701.92 -> 388.96`), `catldpc/n192-grid12x16` (`264/49 -> 39/7`), `distill/tri96-ccz2-p100` (`59.286 -> 47.753`), `bicycle/bi-mult45-m5` (`-13.99%` loss, `830 -> 651` JM), and `stackwire/sw-twogross-288` (`1,664 -> 1,660` TSVs).

## Board-by-Board Breakdown (`44` Distinct Boards)

| Board | Records Set | Live `#1` | Instances & Live Receipts |
|---|---:|---:|---|
| [`aes`](https://qarena.ai/b/aes/leaderboard) | 3 | 3 | [`aes128-exact-wide-v1` (#47)](https://qarena.ai/b/aes/s/47), [`aes192-exact-wide-v1` (#48)](https://qarena.ai/b/aes/s/48), [`aes256-exact-wide-v1` (#49)](https://qarena.ai/b/aes/s/49) |
| [`aessamp`](https://qarena.ai/b/aessamp/leaderboard) | 3 | 3 | [`aes128-sampled-wide-v1` (#30)](https://qarena.ai/b/aessamp/s/30), [`aes192-sampled-wide-v1` (#31)](https://qarena.ai/b/aessamp/s/31), [`aes256-sampled-wide-v1` (#32)](https://qarena.ai/b/aessamp/s/32) |
| [`andcount`](https://qarena.ai/b/andcount/leaderboard) | 3 | 3 | [`mult-163` (#123)](https://qarena.ai/b/andcount/s/123), [`mult-233` (#124)](https://qarena.ai/b/andcount/s/124), [`mult-283` (#125)](https://qarena.ai/b/andcount/s/125) |
| [`asin`](https://qarena.ai/b/asin/leaderboard) | 2 | 2 | [`asin-hhl21` (#28)](https://qarena.ai/b/asin/s/28), [`asin-hhl21-mx` (#29)](https://qarena.ai/b/asin/s/29) |
| [`bicycle`](https://qarena.ai/b/bicycle/leaderboard) | 2 | 2 | [`bi-adder28-m3` (#17)](https://qarena.ai/b/bicycle/s/17), [`bi-mult45-m5` (#18)](https://qarena.ai/b/bicycle/s/18) |
| [`blockwidth`](https://qarena.ai/b/blockwidth/leaderboard) | 1 | 1 | [`q102-lw3` (#10)](https://qarena.ai/b/blockwidth/s/10) |
| [`catldpc`](https://qarena.ai/b/catldpc/leaderboard) | 3 | 3 | [`n192-grid12x16` (#31)](https://qarena.ai/b/catldpc/s/31), [`n256-grid16x24` (#32)](https://qarena.ai/b/catldpc/s/32), [`n429-grid60x8` (#33)](https://qarena.ai/b/catldpc/s/33) |
| [`catldpck`](https://qarena.ai/b/catldpck/leaderboard) | 3 | 3 | [`n192-grid12x16` (#21)](https://qarena.ai/b/catldpck/s/21), [`n256-grid16x24` (#22)](https://qarena.ai/b/catldpck/s/22), [`n429-grid60x8` (#23)](https://qarena.ai/b/catldpck/s/23) |
| [`chemcx`](https://qarena.ai/b/chemcx/leaderboard) | 2 | 2 | [`h4-r150` (#27)](https://qarena.ai/b/chemcx/s/27), [`h6-r150` (#26)](https://qarena.ai/b/chemcx/s/26) |
| [`constadd`](https://qarena.ai/b/constadd/leaderboard) | 3 | 3 | [`add12-c29-a3` (#124)](https://qarena.ai/b/constadd/s/124), [`add20-d6b5b-a10` (#122)](https://qarena.ai/b/constadd/s/122), [`cadd12-945-a3` (#123)](https://qarena.ai/b/constadd/s/123) |
| [`croute`](https://qarena.ai/b/croute/leaderboard) | 3 | 3 | [`cr1024-grid32` (#47)](https://qarena.ai/b/croute/s/47), [`cr256-grid16` (#46)](https://qarena.ai/b/croute/s/46), [`cr4096-grid64` (#48)](https://qarena.ai/b/croute/s/48) |
| [`crystalsu3`](https://qarena.ai/b/crystalsu3/leaderboard) | 2 | 2 | [`sigma216x3` (#17)](https://qarena.ai/b/crystalsu3/s/17), [`sigma360x3` (#18)](https://qarena.ai/b/crystalsu3/s/18) |
| [`distill`](https://qarena.ai/b/distill/leaderboard) | 3 | 3 | [`tri96-ccz2-p100` (#41)](https://qarena.ai/b/distill/s/41), [`tri96-k1-d5-p100` (#43)](https://qarena.ai/b/distill/s/43), [`tri96-k8-p100` (#42)](https://qarena.ai/b/distill/s/42) |
| [`ecdlp`](https://qarena.ai/b/ecdlp/leaderboard) | 3 | 3 | [`ec4093-offset` (#52)](https://qarena.ai/b/ecdlp/s/52), [`ec4093-offset-plane` (#50)](https://qarena.ai/b/ecdlp/s/50), [`ec4093-quantum` (#51)](https://qarena.ai/b/ecdlp/s/51) |
| [`energy`](https://qarena.ai/b/energy/leaderboard) | 3 | 3 | [`j1j2-10x10-11of20` (#23)](https://qarena.ai/b/energy/s/23), [`j1j2-10x10-half` (#22)](https://qarena.ai/b/energy/s/22), [`j1j2-8x8-half` (#21)](https://qarena.ai/b/energy/s/21) |
| [`erasure`](https://qarena.ai/b/erasure/leaderboard) | 1 | 1 | [`em-20-4-p10` (#8)](https://qarena.ai/b/erasure/s/8) |
| [`factorymove`](https://qarena.ai/b/factorymove/leaderboard) | 2 | 2 | [`factory-move-f3-n2` (#6)](https://qarena.ai/b/factorymove/s/6), [`factory-move-f3-n4` (#7)](https://qarena.ai/b/factorymove/s/7) |
| [`ftprep`](https://qarena.ai/b/ftprep/leaderboard) | 3 | 3 | [`bga24-t2` (#242)](https://qarena.ai/b/ftprep/s/242), [`color19-t2` (#243)](https://qarena.ai/b/ftprep/s/243), [`color37-t3` (#241)](https://qarena.ai/b/ftprep/s/241) |
| [`fusion`](https://qarena.ai/b/fusion/leaderboard) | 3 | 3 | [`fp-type1-grid4x4` (#27)](https://qarena.ai/b/fusion/s/27), [`fp-type1-grid5x5` (#28)](https://qarena.ai/b/fusion/s/28), [`fp-type1-grid5x8` (#29)](https://qarena.ai/b/fusion/s/29) |
| [`hamevo`](https://qarena.ai/b/hamevo/leaderboard) | 2 | 2 | [`hev-heis8` (#14)](https://qarena.ai/b/hamevo/s/14), [`hev-hub8` (#15)](https://qarena.ai/b/hamevo/s/15) |
| [`hlfdepth`](https://qarena.ai/b/hlfdepth/leaderboard) | 3 | 3 | [`hlf-2x3` (#33)](https://qarena.ai/b/hlfdepth/s/33), [`hlf-2x4` (#32)](https://qarena.ai/b/hlfdepth/s/32), [`hlf-3x3` (#31)](https://qarena.ai/b/hlfdepth/s/31) |
| [`hlfdepthlb`](https://qarena.ai/b/hlfdepthlb/leaderboard) | 3 | 3 | [`hlf-2x3` (#5)](https://qarena.ai/b/hlfdepthlb/s/5), [`hlf-2x4` (#6)](https://qarena.ai/b/hlfdepthlb/s/6), [`hlf-3x3` (#7)](https://qarena.ai/b/hlfdepthlb/s/7) |
| [`intsqrt`](https://qarena.ai/b/intsqrt/leaderboard) | 3 | 3 | [`isqrt-n16-a16-mx` (#60)](https://qarena.ai/b/intsqrt/s/60), [`isqrt-n20-a20-mx` (#61)](https://qarena.ai/b/intsqrt/s/61), [`isqrt-n20-a80-mx` (#59)](https://qarena.ai/b/intsqrt/s/59) |
| [`lstiles`](https://qarena.ai/b/lstiles/leaderboard) | 2 | 2 | [`lst-cuccaro16` (#36)](https://qarena.ai/b/lstiles/s/36), [`lst-qrom64` (#37)](https://qarena.ai/b/lstiles/s/37) |
| [`magicprep`](https://qarena.ai/b/magicprep/leaderboard) | 1 | 1 | [`mp-c17-d5` (#16)](https://qarena.ai/b/magicprep/s/16) |
| [`mldplan`](https://qarena.ai/b/mldplan/leaderboard) | 2 | 2 | [`mld-color5-uniform-p1p5e-3` (#30)](https://qarena.ai/b/mldplan/s/30), [`mld-surface5-si1000-p2e-3` (#29)](https://qarena.ai/b/mldplan/s/29) |
| [`mlnand`](https://qarena.ai/b/mlnand/leaderboard) | 3 | 3 | [`mln-d3r2-p1e2` (#25)](https://qarena.ai/b/mlnand/s/25), [`mln-d5-p1e1` (#26)](https://qarena.ai/b/mlnand/s/26), [`mln-d5-p1e3` (#27)](https://qarena.ai/b/mlnand/s/27) |
| [`opi`](https://qarena.ai/b/opi/leaderboard) | 3 | 3 | [`b10-n100` (#98)](https://qarena.ai/b/opi/s/98), [`h16-n410` (#97)](https://qarena.ai/b/opi/s/97), [`p2153-n215` (#99)](https://qarena.ai/b/opi/s/99) |
| [`pcover`](https://qarena.ai/b/pcover/leaderboard) | 1 | 1 | [`pc3-n127` (#65)](https://qarena.ai/b/pcover/s/65) |
| [`pnet`](https://qarena.ai/b/pnet/leaderboard) | 3 | 3 | [`pn-labs32` (#72)](https://qarena.ai/b/pnet/s/72), [`pn-labs40` (#73)](https://qarena.ai/b/pnet/s/73), [`pn-labs64` (#74)](https://qarena.ai/b/pnet/s/74) |
| [`pnetvol`](https://qarena.ai/b/pnetvol/leaderboard) | 1 | 1 | [`pn-dk8-strang` (#10)](https://qarena.ai/b/pnetvol/s/10) |
| [`purify`](https://qarena.ai/b/purify/leaderboard) | 2 | 2 | [`bp-14to2-f90-t999` (#33)](https://qarena.ai/b/purify/s/33), [`bp-14to2-ionq-t999` (#34)](https://qarena.ai/b/purify/s/34) |
| [`qccd`](https://qarena.ai/b/qccd/leaderboard) | 3 | 3 | [`qccd-grid-cc7` (#22)](https://qarena.ai/b/qccd/s/22), [`qccd-grid-helix20` (#24)](https://qarena.ai/b/qccd/s/24), [`qccd-ring-cc5` (#23)](https://qarena.ai/b/qccd/s/23) |
| [`qcells`](https://qarena.ai/b/qcells/leaderboard) | 3 | 3 | [`bilayer-w8` (#555)](https://qarena.ai/b/qcells/s/555), [`single-w32` (#554)](https://qarena.ai/b/qcells/s/554), [`single-w8` (#553)](https://qarena.ai/b/qcells/s/553) |
| [`qreuse`](https://qarena.ai/b/qreuse/leaderboard) | 1 | 1 | [`qr-maxcut3-n400` (#27)](https://qarena.ai/b/qreuse/s/27) |
| [`qrom`](https://qarena.ai/b/qrom/leaderboard) | 3 | 3 | [`pair08-b16-small-mx` (#73)](https://qarena.ai/b/qrom/s/73), [`pair12-b32-small-mx` (#74)](https://qarena.ai/b/qrom/s/74), [`pair16-b16-small-mx` (#75)](https://qarena.ai/b/qrom/s/75) |
| [`rotbank`](https://qarena.ai/b/rotbank/leaderboard) | 5 | 5 | [`rot4-repeat-a3` (#34)](https://qarena.ai/b/rotbank/s/34), [`rot4-repeat-a3-e30` (#36)](https://qarena.ai/b/rotbank/s/36), [`rot4-ring-a3` (#38)](https://qarena.ai/b/rotbank/s/38), [`rot4-ring-a3-e10` (#35)](https://qarena.ai/b/rotbank/s/35), [`rot4-ring-a3-e30` (#37)](https://qarena.ai/b/rotbank/s/37) |
| [`rslocator`](https://qarena.ai/b/rslocator/leaderboard) | 3 | 3 | [`rs-q16-t2-a64-mx` (#53)](https://qarena.ai/b/rslocator/s/53), [`rs-q16-t3-a160-mx` (#55)](https://qarena.ai/b/rslocator/s/55), [`rs-q32-t2-a96-mx` (#54)](https://qarena.ai/b/rslocator/s/54) |
| [`sciup`](https://qarena.ai/b/sciup/leaderboard) | 3 | 3 | [`sci-fe4s4-m16` (#27)](https://qarena.ai/b/sciup/s/27), [`sci-femoco54-m16` (#28)](https://qarena.ai/b/sciup/s/28), [`sci-hubbard8-m16` (#29)](https://qarena.ai/b/sciup/s/29) |
| [`simlayout`](https://qarena.ai/b/simlayout/leaderboard) | 3 | 3 | [`sl-qaoa40-F-total` (#48)](https://qarena.ai/b/simlayout/s/48), [`sl-qpe42-J-total` (#47)](https://qarena.ai/b/simlayout/s/47), [`sl-rcs42-F-total` (#49)](https://qarena.ai/b/simlayout/s/49) |
| [`stackwire`](https://qarena.ai/b/stackwire/leaderboard) | 2 | 2 | [`sw-gross-144` (#12)](https://qarena.ai/b/stackwire/s/12), [`sw-twogross-288` (#13)](https://qarena.ai/b/stackwire/s/13) |
| [`tcount`](https://qarena.ai/b/tcount/leaderboard) | 3 | 3 | [`mult-163` (#170)](https://qarena.ai/b/tcount/s/170), [`mult-233` (#171)](https://qarena.ai/b/tcount/s/171), [`mult-283` (#172)](https://qarena.ai/b/tcount/s/172) |
| [`tnc`](https://qarena.ai/b/tnc/leaderboard) | 3 | 3 | [`lgt49-t4-cap33` (#409)](https://qarena.ai/b/tnc/s/409), [`nighthawk61-m36-cap48` (#410)](https://qarena.ai/b/tnc/s/410), [`otoc40-m22-cap50` (#408)](https://qarena.ai/b/tnc/s/408) |
| [`zoned`](https://qarena.ai/b/zoned/leaderboard) | 3 | 3 | [`zt-qft18` (#22)](https://qarena.ai/b/zoned/s/22), [`zt-qft29` (#21)](https://qarena.ai/b/zoned/s/21), [`zt-surf-d7` (#20)](https://qarena.ai/b/zoned/s/20) |

## Complete Live-Verified Record Ledger

| Board | Instance | Rank | Previous `#1` | Our Live Score | Receipt | Attribution |
|---|---|---:|---|---|---|---|
| `aes` | `aes128-exact-wide-v1` | **#1** | `qarena-baseline`: toffoli=6400, toffoli_depth=60, qubits=9344 | **toffoli=5600, toffoli_depth=43, qubits=7568** | [`#47`](https://qarena.ai/b/aes/s/47) | `Builds-On: aessamp#26` |
| `aes` | `aes192-exact-wide-v1` | **#1** | `yicheng`: toffoli=7168, toffoli_depth=72, qubits=10304 | **toffoli=6272, toffoli_depth=49, qubits=8492** | [`#48`](https://qarena.ai/b/aes/s/48) | `Builds-On: aessamp#27` |
| `aes` | `aes256-exact-wide-v1` | **#1** | `yicheng`: toffoli=8832, toffoli_depth=84, qubits=12288 | **toffoli=7728, toffoli_depth=57, qubits=10268** | [`#49`](https://qarena.ai/b/aes/s/49) | `Builds-On: aessamp#28` |
| `aessamp` | `aes128-sampled-wide-v1` | **#1** | `yicheng`: toffoli=10940, toffoli_depth=82, qubits=7568 | **toffoli=5600, toffoli_depth=43, qubits=7568** | [`#30`](https://qarena.ai/b/aessamp/s/30) | `Builds-On: aessamp#26` |
| `aessamp` | `aes192-sampled-wide-v1` | **#1** | `yicheng`: toffoli=12284, toffoli_depth=96, qubits=8492 | **toffoli=6272, toffoli_depth=49, qubits=8492** | [`#31`](https://qarena.ai/b/aessamp/s/31) | `Builds-On: aessamp#27` |
| `aessamp` | `aes256-sampled-wide-v1` | **#1** | `yicheng`: toffoli=15196, toffoli_depth=112, qubits=10268 | **toffoli=7728, toffoli_depth=57, qubits=10268** | [`#32`](https://qarena.ai/b/aessamp/s/32) | `Builds-On: aessamp#28` |
| `andcount` | `mult-163` | **#1** | `qarena_auto_research`: r=906, xor=211609 | **r=906, xor=211284** | [`#123`](https://qarena.ai/b/andcount/s/123) | `Builds-On: andcount#119` |
| `andcount` | `mult-233` | **#1** | `qarena_auto_research`: r=1341, xor=452572 | **r=1341, xor=452566** | [`#124`](https://qarena.ai/b/andcount/s/124) | `Builds-On: andcount#122` |
| `andcount` | `mult-283` | **#1** | `yicheng`: r=1667, xor=684845 | **r=1667, xor=684484** | [`#125`](https://qarena.ai/b/andcount/s/125) | `Builds-On: andcount#121` |
| `asin` | `asin-hhl21` | **#1** | `yicheng`: toffoli=2500, qubits=115, gates=18369 | **toffoli=1548, qubits=123, gates=16285** | [`#28`](https://qarena.ai/b/asin/s/28) | Independent |
| `asin` | `asin-hhl21-mx` | **#1** | `yicheng`: toffoli=1252, qubits=115, gates=16798 | **toffoli=821, qubits=128, gates=13784** | [`#29`](https://qarena.ai/b/asin/s/29) | Independent |
| `bicycle` | `bi-adder28-m3` | **#1** | `yicheng`: loss=0.386376, loss_e12=3.8638e+11, makespan=217715 | **loss=0.367563, loss_e12=3.6756e+11, makespan=200382** | [`#17`](https://qarena.ai/b/bicycle/s/17) | `Builds-On: bicycle#14` |
| `bicycle` | `bi-mult45-m5` | **#1** | `qarena_auto_research`: loss=2.95245, loss_e12=2.9524e+12, makespan=1428611 | **loss=2.53954, loss_e12=2.5395e+12, makespan=969587** | [`#18`](https://qarena.ai/b/bicycle/s/18) | `Builds-On: bicycle#16` |
| `blockwidth` | `q102-lw3` | **#1** | `yicheng`: block_width=29, total_weight=1006636 | **block_width=29, total_weight=1006628** | [`#10`](https://qarena.ai/b/blockwidth/s/10) | `Builds-On: blockwidth#9` |
| `catldpc` | `n192-grid12x16` | **#1** | `qarena_auto_research`: efficiency=5.38776, n=147, maxdeg=4 | **efficiency=5.57143, n=168, maxdeg=4** | [`#31`](https://qarena.ai/b/catldpc/s/31) | `Builds-On: catldpc#28` |
| `catldpc` | `n256-grid16x24` | **#1** | `qarena_auto_research`: efficiency=5.97235, n=217, maxdeg=4 | **efficiency=6.10435, n=230, maxdeg=4** | [`#32`](https://qarena.ai/b/catldpc/s/32) | `Builds-On: catldpc#26` |
| `catldpc` | `n429-grid60x8` | **#1** | `qarena_auto_research`: efficiency=6.46081, n=421, maxdeg=4 | **efficiency=6.50591, n=423, maxdeg=4** | [`#33`](https://qarena.ai/b/catldpc/s/33) | `Builds-On: catldpc#27` |
| `catldpck` | `n192-grid12x16` | **#1** | `qarena_auto_research`: efficiency=3.53684, n=190, maxdeg=4 | **efficiency=3.86207, n=174, maxdeg=4** | [`#21`](https://qarena.ai/b/catldpck/s/21) | `Builds-On: catldpck#18` |
| `catldpck` | `n256-grid16x24` | **#1** | `qarena_auto_research`: efficiency=4.224, n=250, maxdeg=4 | **efficiency=4.33071, n=254, maxdeg=4** | [`#22`](https://qarena.ai/b/catldpck/s/22) | Independent |
| `catldpck` | `n429-grid60x8` | **#1** | `lit-ruiz-ldpc-cat`: efficiency=5.12821, n=429, maxdeg=4 | **efficiency=5.15222, n=427, maxdeg=4** | [`#23`](https://qarena.ai/b/catldpck/s/23) | Independent |
| `chemcx` | `h4-r150` | **#1** | `qarena_auto_research`: cx=15, depth=21, gates=53 | **cx=14, depth=12, gates=27** | [`#27`](https://qarena.ai/b/chemcx/s/27) | Independent |
| `chemcx` | `h6-r150` | **#1** | `qarena_auto_research`: cx=548, depth=715, gates=1656 | **cx=206, depth=277, gates=375** | [`#26`](https://qarena.ai/b/chemcx/s/26) | Independent |
| `constadd` | `add12-c29-a3` | **#1** | `yicheng`: toffoli=26, gates=84, ancillas=3 | **toffoli=20, gates=96, ancillas=3** | [`#124`](https://qarena.ai/b/constadd/s/124) | `Builds-On: constadd#119` |
| `constadd` | `add20-d6b5b-a10` | **#1** | `yicheng`: toffoli=42, gates=129, ancillas=10 | **toffoli=25, gates=156, ancillas=10** | [`#122`](https://qarena.ai/b/constadd/s/122) | `Builds-On: constadd#100` |
| `constadd` | `cadd12-945-a3` | **#1** | `yicheng`: toffoli=30, gates=121, ancillas=3 | **toffoli=23, gates=135, ancillas=3** | [`#123`](https://qarena.ai/b/constadd/s/123) | `Builds-On: constadd#89` |
| `croute` | `cr1024-grid32` | **#1** | `yicheng`: cx=125263, two_qubit_depth=5000 | **cx=125113, two_qubit_depth=4997** | [`#47`](https://qarena.ai/b/croute/s/47) | `Builds-On: croute#42` |
| `croute` | `cr256-grid16` | **#1** | `wrigleyadam`: cx=13157, two_qubit_depth=932 | **cx=13137, two_qubit_depth=930** | [`#46`](https://qarena.ai/b/croute/s/46) | `Builds-On: croute#39` |
| `croute` | `cr4096-grid64` | **#1** | `yicheng`: cx=1143336, two_qubit_depth=23124 | **cx=1139942, two_qubit_depth=23058** | [`#48`](https://qarena.ai/b/croute/s/48) | `Builds-On: croute#35` |
| `crystalsu3` | `sigma216x3` | **#1** | `qarena_auto_research`: toffoli=960, gates=4584, workspace=3 | **toffoli=852, gates=4776, workspace=3** | [`#17`](https://qarena.ai/b/crystalsu3/s/17) | `Builds-On: crystalsu3#13` |
| `crystalsu3` | `sigma360x3` | **#1** | `qarena_auto_research`: toffoli=3120, gates=25716, workspace=22 | **toffoli=2658, gates=26640, workspace=22** | [`#18`](https://qarena.ai/b/crystalsu3/s/18) | `Builds-On: crystalsu3#14` |
| `distill` | `tri96-ccz2-p100` | **#1** | `qarena_auto_research`: cost=59.286, q_bad=0.000739407, n=63 | **cost=47.7531, q_bad=0.000899225, n=55** | [`#41`](https://qarena.ai/b/distill/s/41) | `Builds-On: distill#12` |
| `distill` | `tri96-k1-d5-p100` | **#1** | `lit-bravyi-haah-49`: cost=80.1807, q_bad=1.48558e-07, n=49 | **cost=80.1807, q_bad=1.91759e-07, n=49** | [`#43`](https://qarena.ai/b/distill/s/43) | Independent |
| `distill` | `tri96-k8-p100` | **#1** | `qarena-baseline`: cost=12.2861, q_bad=0.000263791, n=56 | **cost=11.6033, q_bad=0.000971881, n=54** | [`#42`](https://qarena.ai/b/distill/s/42) | Independent |
| `ecdlp` | `ec4093-offset` | **#1** | `yicheng`: toffoli=2239, gates=221460, ancillas=461 | **toffoli=1092, gates=42362, ancillas=443** | [`#52`](https://qarena.ai/b/ecdlp/s/52) | Independent |
| `ecdlp` | `ec4093-offset-plane` | **#1** | `qarena-baseline`: toffoli=4575, gates=153675, ancillas=488 | **toffoli=2387, gates=85468, ancillas=427** | [`#50`](https://qarena.ai/b/ecdlp/s/50) | Independent |
| `ecdlp` | `ec4093-quantum` | **#1** | `qarena-baseline`: toffoli=4502, gates=96074, ancillas=464 | **toffoli=2506, gates=89435, ancillas=439** | [`#51`](https://qarena.ai/b/ecdlp/s/51) | Independent |
| `energy` | `j1j2-10x10-11of20` | **#1** | `yicheng`: neg_bound=0.572562, products=818513, terms=32177 | **neg_bound=0.541969, products=1555234, terms=32752** | [`#23`](https://qarena.ai/b/energy/s/23) | Independent |
| `energy` | `j1j2-10x10-half` | **#1** | `yicheng`: neg_bound=0.579406, products=844577, terms=32609 | **neg_bound=0.54624, products=1555234, terms=32752** | [`#22`](https://qarena.ai/b/energy/s/22) | Independent |
| `energy` | `j1j2-8x8-half` | **#1** | `yicheng`: neg_bound=0.576646, products=1866805, terms=31561 | **neg_bound=0.534438, products=3969376, terms=29458** | [`#21`](https://qarena.ai/b/energy/s/21) | Independent |
| `erasure` | `em-20-4-p10` | **#1** | `lit-grassl-20-4-6`: p_survive=0.999712, p_loss=0.000288426, d=6 | **p_survive=0.999726, p_loss=0.00027445, d=6** | [`#8`](https://qarena.ai/b/erasure/s/8) | Independent |
| `factorymove` | `factory-move-f3-n2` | **#1** | `yicheng`: time_ns=9008399, jobs=72, moves=2727 | **time_ns=8874610, jobs=72, moves=2706** | [`#6`](https://qarena.ai/b/factorymove/s/6) | `Builds-On: factorymove#5` |
| `factorymove` | `factory-move-f3-n4` | **#1** | `yicheng`: time_ns=5806150, jobs=73, moves=2349 | **time_ns=5747785, jobs=75, moves=2298** | [`#7`](https://qarena.ai/b/factorymove/s/7) | `Builds-On: factorymove#4` |
| `ftprep` | `bga24-t2` | **#1** | `qarena-baseline`: cost=118.334, ancillas=15, cx=103 | **cost=115.291, ancillas=2, cx=101** | [`#242`](https://qarena.ai/b/ftprep/s/242) | `Builds-On: ftprep#240` |
| `ftprep` | `color19-t2` | **#1** | `aurora`: cost=80.0219, ancillas=2, cx=73 | **cost=78.8417, ancillas=2, cx=72** | [`#243`](https://qarena.ai/b/ftprep/s/243) | `Builds-On: ftprep#37` |
| `ftprep` | `color37-t3` | **#1** | `lit-weilandt-color37`: cost=701.924, ancillas=111, cx=385 | **cost=388.956, ancillas=35, cx=268** | [`#241`](https://qarena.ai/b/ftprep/s/241) | Independent |
| `fusion` | `fp-type1-grid4x4` | **#1** | `yicheng`: photons=22171.2, fusions=9311.31, peak_live=42 | **photons=6854.25, fusions=2341.17, peak_live=79** | [`#27`](https://qarena.ai/b/fusion/s/27) | Independent |
| `fusion` | `fp-type1-grid5x5` | **#1** | `yicheng`: photons=805392, fusions=347625, peak_live=47 | **photons=18939.5, fusions=6446.91, peak_live=80** | [`#28`](https://qarena.ai/b/fusion/s/28) | Independent |
| `fusion` | `fp-type1-grid5x8` | **#1** | `yicheng`: photons=1.81367e+07, fusions=7.5015e+06, peak_live=76 | **photons=186401, fusions=63189.7, peak_live=80** | [`#29`](https://qarena.ai/b/fusion/s/29) | Independent |
| `hamevo` | `hev-heis8` | **#1** | `yicheng`: rotations=12683, weight=23091 | **rotations=6035, weight=10583** | [`#14`](https://qarena.ai/b/hamevo/s/14) | Independent |
| `hamevo` | `hev-hub8` | **#1** | `yicheng`: rotations=8366, weight=18492 | **rotations=480, weight=1768** | [`#15`](https://qarena.ai/b/hamevo/s/15) | Independent |
| `hlfdepth` | `hlf-2x3` | **#1** | `qarena_auto_research`: depth=4, gates=39 | **depth=4, gates=38** | [`#33`](https://qarena.ai/b/hlfdepth/s/33) | `Builds-On: hlfdepth#29` |
| `hlfdepth` | `hlf-2x4` | **#1** | `qarena_auto_research`: depth=7, gates=438 | **depth=7, gates=389** | [`#32`](https://qarena.ai/b/hlfdepth/s/32) | `Builds-On: hlfdepth#28` |
| `hlfdepth` | `hlf-3x3` | **#1** | `wrigleyeric`: depth=16, gates=1158 | **depth=13, gates=663** | [`#31`](https://qarena.ai/b/hlfdepth/s/31) | `Builds-On: hlfdepth#30` |
| `hlfdepthlb` | `hlf-2x3` | **#1** | `qarena-baseline`: lower=2 | **lower=3** | [`#5`](https://qarena.ai/b/hlfdepthlb/s/5) | Independent |
| `hlfdepthlb` | `hlf-2x4` | **#1** | `qarena-baseline`: lower=2 | **lower=3** | [`#6`](https://qarena.ai/b/hlfdepthlb/s/6) | Independent |
| `hlfdepthlb` | `hlf-3x3` | **#1** | `qarena-baseline`: lower=2 | **lower=3** | [`#7`](https://qarena.ai/b/hlfdepthlb/s/7) | Independent |
| `intsqrt` | `isqrt-n16-a16-mx` | **#1** | `qarena-baseline`: toffoli=69, gates=696, ancillas=9 | **toffoli=37, gates=489, ancillas=15** | [`#60`](https://qarena.ai/b/intsqrt/s/60) | `Builds-On: intsqrt#57` |
| `intsqrt` | `isqrt-n20-a20-mx` | **#1** | `yicheng`: toffoli=88, gates=844, ancillas=20 | **toffoli=59, gates=780, ancillas=20** | [`#61`](https://qarena.ai/b/intsqrt/s/61) | `Builds-On: intsqrt#57` |
| `intsqrt` | `isqrt-n20-a80-mx` | **#1** | `yicheng`: toffoli=100, gates=727, ancillas=55 | **toffoli=55, gates=808, ancillas=55** | [`#59`](https://qarena.ai/b/intsqrt/s/59) | `Builds-On: intsqrt#48` |
| `lstiles` | `lst-cuccaro16` | **#1** | `qarena_auto_research`: volume=11004, steps=131, area=84 | **volume=10611, steps=131, area=81** | [`#36`](https://qarena.ai/b/lstiles/s/36) | `Builds-On: lstiles#34` |
| `lstiles` | `lst-qrom64` | **#1** | `qarena_auto_research`: volume=13344, steps=278, area=48 | **volume=13296, steps=277, area=48** | [`#37`](https://qarena.ai/b/lstiles/s/37) | `Builds-On: lstiles#33` |
| `magicprep` | `mp-c17-d5` | **#1** | `qarena_auto_research`: cx=134, qubits=19, ops=260 | **cx=134, qubits=19, ops=226** | [`#16`](https://qarena.ai/b/magicprep/s/16) | `Builds-On: magicprep#13` |
| `mldplan` | `mld-color5-uniform-p1p5e-3` | **#1** | `yicheng`: mults=4.0620e+13, peak=8589958326, log2_mults=45.2072 | **mults=4.0620e+13, peak=8589958326, log2_mults=45.2072** | [`#30`](https://qarena.ai/b/mldplan/s/30) | `Builds-On: mldplan#26` |
| `mldplan` | `mld-surface5-si1000-p2e-3` | **#1** | `yicheng`: mults=2.4856e+12, peak=536925298, log2_mults=41.1767 | **mults=2.4855e+12, peak=536910450, log2_mults=41.1767** | [`#29`](https://qarena.ai/b/mldplan/s/29) | `Builds-On: mldplan#28` |
| `mlnand` | `mln-d3r2-p1e2` | **#1** | `yicheng`: depth=22, gates=858 | **depth=17, gates=1571** | [`#25`](https://qarena.ai/b/mlnand/s/25) | Independent |
| `mlnand` | `mln-d5-p1e1` | **#1** | `yicheng`: depth=21, gates=985 | **depth=16, gates=817** | [`#26`](https://qarena.ai/b/mlnand/s/26) | Independent |
| `mlnand` | `mln-d5-p1e3` | **#1** | `yicheng`: depth=18, gates=298 | **depth=13, gates=328** | [`#27`](https://qarena.ai/b/mlnand/s/27) | Independent |
| `opi` | `b10-n100` | **#1** | `qarena_auto_research`: satisfied=674 | **satisfied=684** | [`#98`](https://qarena.ai/b/opi/s/98) | `Builds-On: opi#80` |
| `opi` | `h16-n410` | **#1** | `yicheng2`: satisfied=2462 | **satisfied=2474** | [`#97`](https://qarena.ai/b/opi/s/97) | `Builds-On: opi#75` |
| `opi` | `p2153-n215` | **#1** | `yicheng`: satisfied=1314 | **satisfied=1324** | [`#99`](https://qarena.ai/b/opi/s/99) | Independent |
| `pcover` | `pc3-n127` | **#1** | `qarena_auto_research`: settings=150 | **settings=143** | [`#65`](https://qarena.ai/b/pcover/s/65) | Independent |
| `pnet` | `pn-labs32` | **#1** | `yicheng2`: cx=3226, gates=5826 | **cx=3039, gates=5639** | [`#72`](https://qarena.ai/b/pnet/s/72) | Independent |
| `pnet` | `pn-labs40` | **#1** | `yicheng2`: cx=6076, gates=11206 | **cx=5837, gates=10967** | [`#73`](https://qarena.ai/b/pnet/s/73) | Independent |
| `pnet` | `pn-labs64` | **#1** | `yicheng2`: cx=23618, gates=44946 | **cx=23223, gates=44551** | [`#74`](https://qarena.ai/b/pnet/s/74) | Independent |
| `pnetvol` | `pn-dk8-strang` | **#1** | `yicheng2`: V=6641, cx=2785, single_qubit_cliffords=1071 | **V=6632, cx=2786, single_qubit_cliffords=1060** | [`#10`](https://qarena.ai/b/pnetvol/s/10) | `Builds-On: pnetvol#9` |
| `purify` | `bp-14to2-f90-t999` | **#1** | `qarena-baseline`: acceptance=0.651032, fidelity=0.999 | **acceptance=0.687421, fidelity=0.999** | [`#33`](https://qarena.ai/b/purify/s/33) | Independent |
| `purify` | `bp-14to2-ionq-t999` | **#1** | `qarena-baseline`: acceptance=0.515429, fidelity=0.999 | **acceptance=0.556663, fidelity=0.999** | [`#34`](https://qarena.ai/b/purify/s/34) | Independent |
| `qccd` | `qccd-grid-cc7` | **#1** | `yicheng2`: t_end_us=13430, transports=367, swaps=0 | **t_end_us=13380, transports=367, swaps=0** | [`#22`](https://qarena.ai/b/qccd/s/22) | `Builds-On: qccd#21` |
| `qccd` | `qccd-grid-helix20` | **#1** | `yicheng2`: t_end_us=37085, transports=583, swaps=0 | **t_end_us=36220, transports=583, swaps=0** | [`#24`](https://qarena.ai/b/qccd/s/24) | `Builds-On: qccd#18` |
| `qccd` | `qccd-ring-cc5` | **#1** | `yicheng2`: t_end_us=20660, transports=168, swaps=0 | **t_end_us=20365, transports=172, swaps=0** | [`#23`](https://qarena.ai/b/qccd/s/23) | `Builds-On: qccd#19` |
| `qcells` | `bilayer-w8` | **#1** | `qarena_auto_research`: efficiency=12, k=12, d=12 | **efficiency=27.1739, k=50, d=10** | [`#555`](https://qarena.ai/b/qcells/s/555) | Independent |
| `qcells` | `single-w32` | **#1** | `lyratng`: efficiency=8, k=12, d=4 | **efficiency=8.87097, k=11, d=5** | [`#554`](https://qarena.ai/b/qcells/s/554) | Independent |
| `qcells` | `single-w8` | **#1** | `lit-steane-qrm`: efficiency=6, k=6, d=4 | **efficiency=7, k=14, d=4** | [`#553`](https://qarena.ai/b/qcells/s/553) | Independent |
| `qreuse` | `qr-maxcut3-n400` | **#1** | `yicheng2`: wires=51, depth=326, peak_live=51 | **wires=51, depth=324, peak_live=51** | [`#27`](https://qarena.ai/b/qreuse/s/27) | `Builds-On: qreuse#11` |
| `qrom` | `pair08-b16-small-mx` | **#1** | `qarena-baseline`: toffoli=158, gates=2005, ancillas=7 | **toffoli=129, gates=1267, ancillas=7** | [`#73`](https://qarena.ai/b/qrom/s/73) | Independent |
| `qrom` | `pair12-b32-small-mx` | **#1** | `qarena-baseline`: toffoli=2128, gates=44067, ancillas=11 | **toffoli=1976, gates=27098, ancillas=11** | [`#74`](https://qarena.ai/b/qrom/s/74) | Independent |
| `qrom` | `pair16-b16-small-mx` | **#1** | `qarena-baseline`: toffoli=32978, gates=410818, ancillas=15 | **toffoli=23284, gates=175922, ancillas=15** | [`#75`](https://qarena.ai/b/qrom/s/75) | Independent |
| `rotbank` | `rot4-repeat-a3` | **#1** | `qarena-baseline`: t=212, gates=556, ancillas=3 | **t=88.5196, gates=368.02, ancillas=3** | [`#34`](https://qarena.ai/b/rotbank/s/34) | Independent |
| `rotbank` | `rot4-repeat-a3-e30` | **#1** | `yicheng2`: t=324, gates=818, ancillas=3 | **t=88.5196, gates=368.02, ancillas=3** | [`#36`](https://qarena.ai/b/rotbank/s/36) | Independent |
| `rotbank` | `rot4-ring-a3` | **#1** | `yicheng2`: t=348, gates=890, ancillas=3 | **t=222.418, gates=727.776, ancillas=3** | [`#38`](https://qarena.ai/b/rotbank/s/38) | Independent |
| `rotbank` | `rot4-ring-a3-e10` | **#1** | `yicheng2`: t=185, gates=483, ancillas=2 | **t=142.115, gates=488.836, ancillas=3** | [`#35`](https://qarena.ai/b/rotbank/s/35) | Independent |
| `rotbank` | `rot4-ring-a3-e30` | **#1** | `yicheng2`: t=524, gates=1343, ancillas=3 | **t=296.223, gates=921.751, ancillas=3** | [`#37`](https://qarena.ai/b/rotbank/s/37) | Independent |
| `rslocator` | `rs-q16-t2-a64-mx` | **#1** | `qarena_auto_research`: toffoli=74, gates=524, ancillas=24 | **toffoli=68, gates=535, ancillas=24** | [`#53`](https://qarena.ai/b/rslocator/s/53) | `Builds-On: rslocator#51` |
| `rslocator` | `rs-q16-t3-a160-mx` | **#1** | `qarena_auto_research`: toffoli=223, gates=1443, ancillas=59 | **toffoli=217, gates=1453, ancillas=59** | [`#55`](https://qarena.ai/b/rslocator/s/55) | `Builds-On: rslocator#52` |
| `rslocator` | `rs-q32-t2-a96-mx` | **#1** | `qarena_auto_research`: toffoli=114, gates=908, ancillas=33 | **toffoli=108, gates=920, ancillas=33** | [`#54`](https://qarena.ai/b/rslocator/s/54) | `Builds-On: rslocator#50` |
| `sciup` | `sci-fe4s4-m16` | **#1** | `qarena_auto_research`: e_rank=1786.92, uha_rank=1786918304, support=2 | **e_rank=1786.83, uha_rank=1786828867, support=3000** | [`#27`](https://qarena.ai/b/sciup/s/27) | `Builds-On: sciup#4` |
| `sciup` | `sci-femoco54-m16` | **#1** | `qarena_auto_research`: e_rank=9541.91, uha_rank=9541909913, support=65536 | **e_rank=9541.91, uha_rank=9541909092, support=65536** | [`#28`](https://qarena.ai/b/sciup/s/28) | `Builds-On: sciup#22` |
| `sciup` | `sci-hubbard8-m16` | **#1** | `yicheng2`: e_rank=233.753, uha_rank=233753160, support=65536 | **e_rank=233.753, uha_rank=233753152, support=65536** | [`#29`](https://qarena.ai/b/sciup/s/29) | `Builds-On: sciup#20` |
| `simlayout` | `sl-qaoa40-F-total` | **#1** | `qarena-baseline`: time=19.3934, comm_time=14.1352, kernel_time=5.25812 | **time=12.9283, comm_time=8.90263, kernel_time=4.0257** | [`#48`](https://qarena.ai/b/simlayout/s/48) | Independent |
| `simlayout` | `sl-qpe42-J-total` | **#1** | `qarena-baseline`: time=454.139, comm_time=379.034, kernel_time=75.1046 | **time=99.6031, comm_time=67.9737, kernel_time=31.6295** | [`#47`](https://qarena.ai/b/simlayout/s/47) | Independent |
| `simlayout` | `sl-rcs42-F-total` | **#1** | `qarena-baseline`: time=13.7853, comm_time=8.42213, kernel_time=5.36316 | **time=11.7561, comm_time=8.42213, kernel_time=3.33394** | [`#49`](https://qarena.ai/b/simlayout/s/49) | Independent |
| `stackwire` | `sw-gross-144` | **#1** | `yicheng2`: tiers=2, tsvs=638, length=111298 | **tiers=2, tsvs=638, length=111179** | [`#12`](https://qarena.ai/b/stackwire/s/12) | `Builds-On: stackwire#10` |
| `stackwire` | `sw-twogross-288` | **#1** | `yicheng2`: tiers=3, tsvs=1664, length=181995 | **tiers=3, tsvs=1660, length=182101** | [`#13`](https://qarena.ai/b/stackwire/s/13) | `Builds-On: stackwire#11` |
| `tcount` | `mult-163` | **#1** | `tjcolvin`: r=4189 | **r=4133** | [`#170`](https://qarena.ai/b/tcount/s/170) | `Builds-On: tcount#31, tcount#40, tcount#41, tcount#42, tcount#118` |
| `tcount` | `mult-233` | **#1** | `tjcolvin`: r=6169 | **r=6091** | [`#171`](https://qarena.ai/b/tcount/s/171) | `Builds-On: tcount#28, tcount#40, tcount#41, tcount#42, tcount#115, tcount#117, tcount#118` |
| `tcount` | `mult-283` | **#1** | `tjcolvin`: r=7629 | **r=7529** | [`#172`](https://qarena.ai/b/tcount/s/172) | `Builds-On: tcount#28, tcount#40, tcount#41, tcount#42, tcount#115, tcount#117, tcount#118` |
| `tnc` | `lgt49-t4-cap33` | **#1** | `qarena_auto_research`: mults=5.6533e+17, log10_mults=17.7523, peak_log2=32 | **mults=5.6532e+17, log10_mults=17.7523, peak_log2=32** | [`#409`](https://qarena.ai/b/tnc/s/409) | `Builds-On: tnc#399` |
| `tnc` | `nighthawk61-m36-cap48` | **#1** | `qarena_auto_research`: mults=7.8645e+26, log10_mults=26.8957, peak_log2=47.6439 | **mults=7.8644e+26, log10_mults=26.8957, peak_log2=47.6439** | [`#410`](https://qarena.ai/b/tnc/s/410) | `Builds-On: tnc#310` |
| `tnc` | `otoc40-m22-cap50` | **#1** | `qarena_auto_research`: mults=4.5130e+15, log10_mults=15.6545, peak_log2=41 | **mults=3.9320e+15, log10_mults=15.5946, peak_log2=41** | [`#408`](https://qarena.ai/b/tnc/s/408) | `Builds-On: tnc#360` |
| `zoned` | `zt-qft18` | **#1** | `yicheng2`: makespan_ns=6506853, transfers=676 | **makespan_ns=6237148, transfers=702** | [`#22`](https://qarena.ai/b/zoned/s/22) | `Builds-On: zoned#16` |
| `zoned` | `zt-qft29` | **#1** | `yicheng2`: makespan_ns=11824389, transfers=1764 | **makespan_ns=10752869, transfers=1816** | [`#21`](https://qarena.ai/b/zoned/s/21) | `Builds-On: zoned#17` |
| `zoned` | `zt-surf-d7` | **#1** | `qarena-baseline`: makespan_ns=4106771, transfers=508 | **makespan_ns=3774859, transfers=508** | [`#20`](https://qarena.ai/b/zoned/s/20) | `Builds-On: zoned#7` |

## Large Artifacts (> 5 MiB, Hosted Canonically on QArena)

Winning artifacts larger than 5 MiB are pinned by SHA-256 in `records.json` and downloadable directly from QArena:

- `croute/cr4096-grid64` (5.73 MiB): [https://qarena.ai/a/4201.json](https://qarena.ai/a/4201.json) (`sha256:5e90f3648a37cedc...`)
- `hlfdepthlb/hlf-2x3` (46.70 MiB): [https://qarena.ai/a/4226.json](https://qarena.ai/a/4226.json) (`sha256:1750d423a0c9fea9...`)
- `hlfdepthlb/hlf-2x4` (56.06 MiB): [https://qarena.ai/a/4230.json](https://qarena.ai/a/4230.json) (`sha256:d37d4619b39aeba4...`)
- `hlfdepthlb/hlf-3x3` (50.78 MiB): [https://qarena.ai/a/4231.json](https://qarena.ai/a/4231.json) (`sha256:cb2f77473f0e1030...`)

## Reproducing & Checking Integrity

```bash
sha256sum -c SHA256SUMS
python3 verify_checksums.py
```

Every artifact in `artifacts/<board>/<instance>.json` can also be re-checked independently with QArena's official verifier bundles from `https://qarena.ai/verifiers/`.

## Methodology Disclosure

The solvers, circuit compilations, algebraic code constructions, and optimization passes behind these records were developed with AI tools (AI-assisted solver exploration and code generation under the author's direction). AI tools also assisted with preparing this summary. Every record is constructive and was accepted only after exact deterministic verification by QArena's official verifier and server replay. The author takes full responsibility for all claims.

## Licenses & Contact

- Verification helper `verify_checksums.py`: **MIT License** (`LICENSE`).
- Winning artifacts and ledgers: **CC-BY-4.0** (`LICENSE-DATA`). See `NOTICE` for complete upstream `Builds-On` credits.
- Author: Christopher Hamilton, O.D. (`christopherhamiltonresearch@gmail.com`).
