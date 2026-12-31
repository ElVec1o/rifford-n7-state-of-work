# Rifford's covering problem: state of work on N_d = 2, with the N_7 = 2 chain (conditional) and N_7 finite (Lean)

Version 0.1.1 (record date of all counts: 2026-12-31 about 07:00 UTC). Changes since 0.1.0: counts refreshed (K5 links 62/62, P3 tiles 384/1,399); the Lean results `N_d >= 2` for `13 <= d <= 30` and `N_7` finite now have their own release (DOI 10.5281/zenodo.25833505, repository rifford-nd30-n7-finite-lean); the S7 tree is rebuilt and a three-cluster pilot passes; the St7R cost estimate is revised. Author: Vico Bonfioli (GitHub: ElVec1o).
Licence: CC-BY-4.0 for text and data, Apache-2.0 for code. Not peer reviewed. AI-assisted (see "AI disclosure").

**Read this first. `N_7 = 2` is NOT proved here, in Lean or on paper.** What exists is (a) a Lean theorem that reduces `N_7 = 2` to nine named
hypotheses, one of which (the case of at most four speeds >= 8) is fully discharged, and (b) a progress record, with counts read from CI ledgers,
for the other eight. Several of them are far from finished (section 3). Separately, `N_7` is finite with an explicit bound (section 2, Lean, no CI rebuild yet).

## 1. What this record is

L. Rifford (*On the time for a runner to get lonely*, arXiv:2111.13688) defines, for `delta_d = 1/(d+2)`, the least number `N_d` of rounds that
covers every `z in [1,inf)^d`; the open question is whether `N_d = 2` for all `d >= 4` (stated as "Conjecture 28" in the project's notes; the
numbering in Rifford's paper was not re-checked for this record). This record collects what we have on that question, with a status label per
claim, so that nothing is read as stronger than it is. `riffordN` in Lean is `CoveringAtInfinity.riffordN`
(release DOI 10.5281/zenodo.24966639, repo `covering-at-infinity`); that this Lean definition is the intended mathematical problem is a reading of the
definitions, which Lean does not check.

## 2. Claims table (status labels: LEAN-CI = kernel-checked in a clean GitHub Actions job, record in this repository; LEAN-LOCAL = kernel-checked in the development tree only, no clean rebuild; RELEASED = in an earlier DOI release; PARTIAL = progress counts only; NOT-DONE)

| # | Claim | Status | Where |
|---|---|---|---|
| A1 | `N_d >= 2` for `4 <= d <= 12` (`two_le_riffordN`) | RELEASED (Lean; covering-at-infinity v1.0.x, DOI 10.5281/zenodo.24966639; CI status as stated in that record) | not re-shipped here |
| A2 | `N_d >= 2` for `13 <= d <= 30` (modules `NdLe19`..`NdLe28`, `NdD29`, `NdD30`; exact witnesses, `decide`) | LEAN-LOCAL (standard axioms in local logs; no clean rebuild; no single combined theorem for `4 <= d <= 30` yet) | `lean/` |
| B1 | `N_5 = 2` (`riffordN_five`) | RELEASED, LEAN-CI (rifford-n5-lean v1.0.1, DOI 10.5281/zenodo.25022471, run 48360829743) | not re-shipped |
| B2 | `N_6 = 2` (`riffordN_six`) | RELEASED, LEAN-CI (rifford-n6 v1.1.0, DOI 10.5281/zenodo.25103754, run 48797468137) | not re-shipped |
| A2 | `N_d >= 2` for `13 <= d <= 30` (`two_le_riffordN_le30`) | RELEASED (Lean; rifford-nd30-n7-finite-lean v1.0.0, DOI 10.5281/zenodo.25833505; clean-checkout CI run 52937120933, 11 modules, standard axioms) | not re-shipped here |
| C1 | `N_7` is finite, `N_7 <= (9 * 72^7)^7` (about 4.9e97): `Delta5.N7.N7_explicit` | RELEASED in rifford-nd30-n7-finite-lean v1.0.0 (DOI 10.5281/zenodo.25833505); the full clean rebuild of its 28,346-module closure is running (run 52957646848) and is not yet recorded; standard axioms per the development-tree log. Uses the Lean seven-speed classification (DOI 10.5281/zenodo.24980247) and 36 certificates of the released nine-runner proof (DOI 10.5281/zenodo.24359604) | `lean/` |
| C2 | `N_7 <= 2` when at most four of the seven speeds are >= 8 (`Delta5.N7K4.K4_final`) | LEAN-CI (run 52019102428: 12 jobs green, its final job failed; final job re-run from those artifacts as run 52073588255, green; standard axioms) | `ledgers/k4_final_*` |
| C3 | `Delta5.WrittenT.N7_of_hyps_L22 : (hK5 hSt6 hSt7 hL22 hAcc hP1 hP2 hBand) -> riffordN 7 = 2` (plus `HypTbl` entering through `hP2`, `hBand`) | LEAN-CI, standard axioms (same runs). The theorem is CONDITIONAL; it is not a proof of `N_7 = 2` | `ledgers/k4_final_*` |
| C4 | `N_7 = 2` | NOT PROVED | section 3 |
| D1 | `N_8`, `N_9`, `N_10`, `N_11` finite (computed + AI-refereed, not Lean) | NOT in this record | -- |

Not claimed anywhere in this record: `N_7 = 2`, `N_d = 2` for any `d >= 7`, the Lonely Runner Conjecture for any number of runners, or any
priority ("first") statement. Allikvere (Zenodo 10.5281/zenodo.22667683; arXiv 2609.02604) claims related finiteness and height-bound results; see credits.

## 3. The N_7 = 2 chain: what is checked and what is open

Wording ladder used here (from the internal M3 specification): statements are **checked in separate CI jobs of `ElVec1o/lrc-n7-lean-replay`**, and matched
to the assembling theorem by the recorded statement hash (`stmt_sha16`, 64-bit hash of the statement source text, plus source and module-list
equality at one repository commit). This is the weakest of the rungs that are honestly claimable: **the cluster theorems carry their hypotheses, and
those hypotheses are discharged by CI ledgers, not by import into one Lean environment.** Therefore every "done" below means "a CI ledger row exists"
and every assembled statement is CONDITIONAL on the CI-verified cluster statements. The shared-definition hash `D` of the M3 design is not yet
recorded in any ledger row, and the git commit is missing from several ledger rows (the four statement-defining files have one commit each in the CI
repository and equal hashes at the commits of the runs from 2026-12-26 on; the two earliest St(5) runs predate that evidence).

Counts are read from the files in `ledgers/` (copied from the working ledgers) and from the GitHub API on 2026-12-30; "pending" items are still running or unlaunched.

| Hypothesis | Content | Done | Open | Evidence |
|---|---|---|---|---|
| (K <= 4) | at most four speeds >= 8 | complete: `K4_final`, 3,669,521 leaves in 159 chunks (+ 8 earlier chunks, 2 old slices) | -- | runs 52019102428, 52073588255 |
| `hK5` | K = 5 slabs/tiles/pins (`AllSlabs5`) | K5 box modules 602/602, PF modules 3,929/3,929 (run 52123992506); glue theorems `hK5_of_lines`, `caseKs5_of_lines` standard axioms (run 52369612858), conditional on (i) the 509 St(5) lines (509/509 PASS, below) and (ii) the 62 link parts `partOk_k` | link parts 62/62 verified (21 waves, part 47 from run 52344437908, part 59 from the split rerun 52764940098); final glue run 52864540987 passes (`usedLines_covered` propext and Quot.sound only; `hK5_of_parts`, `caseKs5_of_parts`, `hK5_of_lines`, `caseKs5_of_lines` standard axioms; 62 hypotheses matched to 62 verified parts by type hash and definition hash) | `ledgers/k5_link_waves_done.tsv`, `ledgers/k5_*` |
| St(5) lines (used by `hK5`, `hTbl`) | `StL` statements, level 1/9 | 513 lines PASS (509 K5 lines + 4 K6-only), 17,359,892 nodes, standard axioms; line 538 by a split rerun (249,237 nodes) | the PASS rows are checked in CI jobs; they are not import-linked into the K5 glue environment (conditional) | `ledgers/st5_513_lines_ledger.tsv`, `st5_line538_split_rerun.tsv` |
| `hTbl` | `TblOK tblL5` (564 table rows, 558 distinct patterns) | 491 rows identical to ledger lines; 6 duplicate rows; 18 by proved symmetry/monotone lemmas (`stL_refl`, `stL_shift`, `stL_mono`); 49 missing lines now certified: 49/49 PASS (1,438,467 nodes, runs 52371784372, 52371956614, 52372118911) | Lean link `hTbl_of_lines` is written but NOT compiled | `ledgers/st5_49_class_c_lines_ledger.tsv` |
| `hSt6` | `St 6 L26` | 91 cluster statements: 67 leaf (580,326 chunks, run 52125248505) + 24 non-leaf (420,722 chunks, run 52285319174), all PASS, standard axioms; assembly theorem `St6_L26_of_clusters` standard axioms (run 52395492595) | conditional on the 91 statements (ExtHyp, matched by hash) and on the cascade lines 208, 5, 527 | `ledgers/l26_*` |
| `hP1` | K = 6 "P1" boxes (224 pieces) | 224/224 PASS, 27,619,992 nodes, standard axioms (runs 51895546811, 51897249393) | aggregation theorem `hP1_of_rows` written, not compiled (state at 2026-12-29) | `ledgers/k6_p1_224_pieces_ledger.tsv` |
| `hP2` | K = 6 "P2" boxes (32 pieces) | 0/32 on CI | all | -- |
| `hAcc` | K = 6 accepted cells (A1-A3) | specification written; nothing run; estimate 15 to 60 slot-hours (estimate, not measured) | all | internal spec only |
| `hBand` | strip `1 <= z_1 < 11/2`, `16 <= z_2 < 320` (P3 plan A: 36 ULOW + 6,515 LAND static boxes + 1,399 TILE boxes) | certificate side for all 1,399 tiles produced on CI, agrees with local lanes on every shared box; static modules compile locally (52/52); Lean replay of tiles: **384 of 1,399 tiles PASS** (434,990,387 of about 637.5M nodes, 68 percent; 1,877 CPU-h kernel time; the converter now prunes unused windows, tiles checked by CI as before) | 1,294 tiles; `St(6; P12345)` and `St(6; F12356)` lists not started; bridges tile to `hBand_of_plan` not compiled | `ledgers/p3_tiles_ledger_asof_*.tsv` |
| `hL22` | `St 6 L22` through the S7 route (`St 6 S7`) | exact certificate of `St 6 S7` checked by exact checkers (12,014,571 nodes; 441,783,749 Lean tokens), certified on CI (run 52114483481) | Lean replay: the cluster tree is rebuilt on CI (250 clusters, 0 digest mismatches), the assembly theorem `St6_S7_of_clusters` compiled as a dry run, and a three-cluster pilot passes; the other 247 clusters are queued (about 450 slot-hours); `St 6 L22` itself is unresolved (22.9M+ nodes) | internal report only |
| `hSt7` | `St7R` (K = 7 certificate, 3.6e8 nodes) | pilot green (run 52344409053); recipe measured 27.4 ms per node on one CI hardware class | **no replay of the 3.6e8 nodes**; projected about 1,800 to 2,050 slot-hours at the central tree-size estimate (3.6e8 nodes; the tree size is itself uncertain, 1.7e8 to 7.2e8 nodes, and is being counted) (the lowest measured recipe; range over hardware +-20 percent); this is the critical path and no node-reducing idea has worked so far | `ST7R` internal reports |

Honest reading: the K <= 4 case is done; K = 5 is complete on the CI side (data checked, links 62/62) but conditional; St(6;L26) clusters are
checked; the strip `hBand` has 384 of 1,399 tiles replayed (27 percent of the tiles, 68 percent of the nodes); `hP2`, `hAcc`, `hL22` (Lean) and above all `hSt7` are open. Every cost figure
marked "projected" or "estimate" is an extrapolation and could be off by a factor of two or more.

## 4. What is NOT proved or not checked

* `N_7 = 2` (C4); `N_d = 2` for `d >= 8`; the full conjecture `N_d = 2` for any `d >= 7`.
* A2 and C1 have no clean rebuild; their "standard axioms" claim rests on local logs of the development tree.
* The truth of `St 6 L22`, `St7R` and the unreplayed parts is supported by exact certificate computations (and annealer margins) but is not kernel-checked.
* The M3 matching is hash-based and weaker than a single Lean environment; the hash covers statement source text, not the meaning of the definitions behind the names.
* The status table in the docstring of `Plan/All/Written/Hyp.lean` (CI repository) is stale (it lists `HypBand` as open and `HypStR17/29/65`); this README is the authoritative status.
* The public CI repository is a working harness; workflow results older than the artifact retention (30 days) and results of repositories made private are only recorded here as ledger copies.

## 5. How to check

* Lean (`lean/`): files that are not in the CI repository (`Delta5/N7/Main.lean`, `N7/LRC7.lean`, `L1Height.lean`, `X9Sieve36.lean`, `X9Final36.lean`, `NdLe19`..`NdD30`).
  They go into the `LRSpectrumFull` library of `ElVec1o/lrc-n7-lean-replay`, which also needs the released nine-runner and seven-speed libraries (DOIs above). Toolchain `leanprover/lean4:v4.30.0`, Mathlib v4.30.0 cache.
  Memory: the largest module (`X9Final36`) peaks at about 8 GB. Run one module at a time. Then `#print axioms` for the headline theorems must list only `propext`, `Classical.choice`, `Quot.sound`.
* The conditional chain and all CI replays: repository `ElVec1o/lrc-n7-lean-replay`, commit `60a4768634bc1d29eb133c2cfb6b717986d0b40e` (all sources named in section 3 are byte-identical at that commit),
  workflows `replay-p3`, `replay-link`, `replay-st5`, `replay-l26`, `l26-assemble`, `n7-k4-regen`, `k5-link-glue` (run ids in `CI_RUNS.tsv`). Ledger row formats are documented in the workflow scripts (`scripts/ci`).
* Re-count: `python3 scripts/recount.py` (provided) reads `ledgers/` and reprints the numbers in section 3.
* Checksums: `MANIFEST.sha256` (`sha256sum -c MANIFEST.sha256`).

## 6. Relation to earlier releases

N_5 and N_6 (B1, B2) and `N_d >= 2` for `d <= 12` (A1) are in their own DOI records and are not duplicated. The sibling records on worst first lonely times
(S_6 <= 55/42, DOI 10.5281/zenodo.25698706; S_7 = 26433/17672, DOI 10.5281/zenodo.25724702) and the one-round constant (rifford-delta6, DOI 10.5281/zenodo.25133674) are separate and not part of this record.
Note on the N_6 record: Zenodo holds a stray second version 25074694 (data pre-release), the paper version is 25073908 / 25103754.

## 7. Credits

Rifford (the covering formulation, `N_d`, the small cases proved in his paper, and the numerics); Allikvere (height bound, finiteness and the unrefereed claims for 14 and 15 runners);
1337isnot1337 (tight eight-speed classification, unrefereed; **not used** in C1); Sungkawichai and Trakulthongchai and M. Rosenfeld (nine-runner proof and the per-prime sieve on which the 36 certificates of C1 rest);
Malikiosis, Santos and Schymura (sum bound); Henriksson (Zenodo 10.5281/zenodo.24752118; cited as prior finiteness-criterion work, not re-read for this record);
Dubats (dated worst-time work, repository `lonely-runner-formal`); D. H. Silver and Y. Zhang (related classification and claims; see the public status ledger `lonely-runner-status-ledger`); Kravitz, Cordella (six speeds).
Lean 4 and Mathlib. A "first" claim is made for nothing here. Corrections are welcome by issue.

## 8. AI disclosure

The Lean sources, certificates, scripts and this text were produced with heavy assistance of AI systems (Anthropic Claude models) under the direction of the
author, who takes responsibility for the content. No AI system is an author. No human expert has read this material. The Lean kernel, not the AI, is the arbiter of the checked statements.
