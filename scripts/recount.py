"""Reprint the counts of section 3 of README.md from ledgers/. Plain text, seconds, no large data."""
import collections, os, sys
L = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "ledgers")
def rows(name, skip=1):
    return [l.rstrip("\n").split("\t") for l in open(os.path.join(L, name))][skip:]
STD = "[propext, Classical.choice, Quot.sound]"
s = rows("st5_513_lines_ledger.tsv")
print("St5 lines PASS+standard:", sum(1 for r in s if r[13] == "PASS" and r[12] == STD), "of", len(s), "nodes", sum(int(r[2]) for r in s))
c = rows("st5_49_class_c_lines_ledger.tsv")
print("St5 class-c lines PASS:", sum(1 for r in c if r[13] == "PASS"), "of", len(c), "nodes", sum(int(r[2]) for r in c))
p = rows("k6_p1_224_pieces_ledger.tsv")
print("P1 pieces PASS+standard:", sum(1 for r in p if r[10] == "PASS" and r[9] == STD), "of", len(p), "nodes", sum(int(r[1]) for r in p))
l = rows("l26_leaf_67_clusters_table.tsv")
print("L26 leaf PASS:", sum(1 for r in l if r[9] == "PASS" and r[10] == "True"), "of", len(l), "chunks", sum(int(r[3]) for r in l))
n = rows("l26_nonleaf_24_clusters_run52285319174.tsv")
print("L26 non-leaf PASS:", sum(1 for r in n if r[6] == "PASS"), "of", len(n), "chunks", sum(int(r[1]) for r in n))
t = rows("p3_tiles_ledger_asof_2026-12-30T0155Z.tsv")
ok = [r for r in t if r[4] == "PASS" and r[7] == "yes"]
print("P3 tiles PASS:", len(ok), "of 1399; nodes", sum(int(r[2]) for r in ok), "cpu_h %.1f" % (sum(float(r[3]) for r in ok) / 3600))
done = [l for l in open(os.path.join(L, "k5_link_waves_done.tsv")) if "replay-link" in l and "verified" in l]
print("K5 link waves verified (3 parts each):", len(done), "(+ part 47 from the mini run)")
