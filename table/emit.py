"""Lean files for witness steps, in the shape of accepted files (L-meta-9921 for HasCircuitSize,
L-meta-9289 for RepSizeAtMost): the circuit as data, FanInTwo/Monotone2 by cases, correctness by decide +kernel."""
OPN = {"and": "PEqualNP.CircuitLowerBounds.GateOp.and", "or": "PEqualNP.CircuitLowerBounds.GateOp.or",
       "not": "PEqualNP.CircuitLowerBounds.GateOp.not"}

def _gates(gates):
    return ", ".join("{ op := %s, inputs := [%s] }" % (OPN[o], ", ".join(map(str, ins))) for o, ins in gates)

def _cases(k):
    return "    rcases hg with " + " | ".join(["rfl"] * k) + " <;> simp\n" if k else "    simp at hg\n"

def has_circuit_size(module, statement, imports, gates, out):
    imps = ["Mathlib"] + [m for m in imports if m != "Mathlib"]
    return ("\n".join("import " + m for m in imps) + "\n\n"
            f"theorem {module} : {statement} := by\n"
            f"  refine ⟨({{ gates := [{_gates(gates)}], output := {out} }} : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩\n"
            "  · intro g hg\n"
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg\n"
            + _cases(len(gates)) +
            "  · intro x\n"
            "    revert x\n"
            "    decide +kernel\n")

def rep_size(module, statement, imports, gates, out):
    imps = ["Mathlib"] + [m for m in imports if m != "Mathlib"]
    return ("\n".join("import " + m for m in imps) + "\n\n"
            f"theorem {module} : {statement} := by\n"
            f"  refine ⟨({{ gates := [{_gates(gates)}], output := {out} }} : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩\n"
            "  · intro g hg\n"
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg\n"
            + _cases(len(gates)) +
            "  · decide +kernel\n")
