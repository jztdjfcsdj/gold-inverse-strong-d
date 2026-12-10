import GoldStrongD.Certificates.Model

namespace GoldStrongD.Certificates.N5I4

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Row 2*a+e is a witness in Gold-preimage coordinates. Rows 0 and 1 are unused. -/
def rows : List Quad := [
  ⟨0,0,0,0⟩,
  ⟨0,0,0,0⟩,
  ⟨2,7,25,29⟩,
  ⟨3,6,24,28⟩,
  ⟨0,6,18,21⟩,
  ⟨3,9,17,26⟩,
  ⟨0,7,8,14⟩,
  ⟨1,6,9,15⟩,
  ⟨0,11,20,30⟩,
  ⟨3,9,17,26⟩,
  ⟨0,6,18,21⟩,
  ⟨1,7,19,20⟩,
  ⟨2,5,26,28⟩,
  ⟨6,13,23,29⟩,
  ⟨0,6,18,21⟩,
  ⟨1,11,22,29⟩,
  ⟨0,15,22,24⟩,
  ⟨2,5,26,28⟩,
  ⟨0,6,18,21⟩,
  ⟨1,11,22,29⟩,
  ⟨0,7,8,14⟩,
  ⟨3,6,24,28⟩,
  ⟨0,6,18,21⟩,
  ⟨1,14,23,25⟩,
  ⟨0,6,18,21⟩,
  ⟨2,7,25,29⟩,
  ⟨0,10,23,28⟩,
  ⟨1,7,19,20⟩,
  ⟨0,6,18,21⟩,
  ⟨2,5,26,28⟩,
  ⟨0,10,23,28⟩,
  ⟨1,6,9,15⟩,
  ⟨0,10,23,28⟩,
  ⟨2,8,16,27⟩,
  ⟨0,7,8,14⟩,
  ⟨1,10,21,31⟩,
  ⟨0,7,8,14⟩,
  ⟨2,13,17,31⟩,
  ⟨0,11,20,30⟩,
  ⟨1,6,9,15⟩,
  ⟨3,4,27,29⟩,
  ⟨2,14,21,24⟩,
  ⟨0,15,22,24⟩,
  ⟨1,7,19,20⟩,
  ⟨4,12,17,24⟩,
  ⟨2,7,25,29⟩,
  ⟨0,11,20,30⟩,
  ⟨1,14,23,25⟩,
  ⟨0,7,8,14⟩,
  ⟨3,4,27,29⟩,
  ⟨0,15,22,24⟩,
  ⟨1,10,21,31⟩,
  ⟨2,7,25,29⟩,
  ⟨4,6,8,11⟩,
  ⟨0,7,8,14⟩,
  ⟨1,10,21,31⟩,
  ⟨0,11,20,30⟩,
  ⟨4,12,17,24⟩,
  ⟨0,10,23,28⟩,
  ⟨1,7,19,20⟩,
  ⟨2,8,16,27⟩,
  ⟨3,15,20,25⟩,
  ⟨0,10,23,28⟩,
  ⟨1,6,9,15⟩
]

/-- A proof obligation for every coordinate hyperplane, checked using kernel reduction. -/
theorem certificate : ∀ a : Fin 32, ∀ e : Bool,
    a.val = 0 ∨ Valid 5 9 4 a.val e (witnessAt rows a.val e) := by
  intro a e
  fin_cases a <;> cases e <;> decide

/-- Extract a mathematical witness; no reliance on the generator's output status. -/
theorem exists_witness (a : Fin 32) (ha : a.val ≠ 0) (e : Bool) :
    ∃ w : Quad, Valid 5 9 4 a.val e w := by
  exact ⟨witnessAt rows a.val e, (certificate a e).resolve_left ha⟩

end GoldStrongD.Certificates.N5I4
