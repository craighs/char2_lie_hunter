import os

src_path = "src/cohomology_h2.rs"
with open(src_path, "r", encoding="utf-8") as f:
    code = f.read()

idx = code.find("    #[test]\n    fn test_stage9_d31_hamiltonian_and_catalog_audit()")
assert idx != -1, "Could not locate test_stage9_d31_hamiltonian_and_catalog_audit"

with open("stage9_body.rs", "r", encoding="utf-8") as f:
    stage9_body = f.read()

code = code[:idx] + stage9_body + "\n}\n"
with open(src_path + ".tmp", "w", encoding="utf-8") as f:
    f.write(code)
    f.flush()
    os.fsync(f.fileno())
os.replace(src_path + ".tmp", src_path)
print("[+] Updated test_stage9_d31_hamiltonian_and_catalog_audit in src/cohomology_h2.rs")
