import GoldStrongD.Certificates.Model

namespace GoldStrongD.Certificates.N5I3

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Row 2*a+e is a witness in Gold-preimage coordinates. Rows 0 and 1 are unused. -/
def rows : List Quad := [
  ⟨0,0,0,0⟩,
  ⟨0,0,0,0⟩,
  ⟨3,15,21,24⟩,
  ⟨2,14,20,25⟩,
  ⟨0,4,25,28⟩,
  ⟨6,12,22,29⟩,
  ⟨3,5,9,14⟩,
  ⟨1,8,17,25⟩,
  ⟨0,9,16,24⟩,
  ⟨2,10,21,28⟩,
  ⟨2,12,23,24⟩,
  ⟨1,3,28,31⟩,
  ⟨0,12,18,31⟩,
  ⟨2,10,21,28⟩,
  ⟨0,2,29,30⟩,
  ⟨1,3,28,31⟩,
  ⟨0,8,19,26⟩,
  ⟨2,12,23,24⟩,
  ⟨0,2,29,30⟩,
  ⟨1,9,18,27⟩,
  ⟨0,12,18,31⟩,
  ⟨2,4,8,15⟩,
  ⟨0,4,25,28⟩,
  ⟨1,13,19,30⟩,
  ⟨0,12,18,31⟩,
  ⟨3,11,20,29⟩,
  ⟨4,7,16,18⟩,
  ⟨1,3,28,31⟩,
  ⟨0,2,29,30⟩,
  ⟨4,6,9,10⟩,
  ⟨0,8,19,26⟩,
  ⟨1,3,28,31⟩,
  ⟨0,9,16,24⟩,
  ⟨2,4,8,15⟩,
  ⟨0,2,29,30⟩,
  ⟨1,8,17,25⟩,
  ⟨0,8,19,26⟩,
  ⟨2,10,21,28⟩,
  ⟨2,4,8,15⟩,
  ⟨1,5,24,29⟩,
  ⟨0,9,16,24⟩,
  ⟨3,11,20,29⟩,
  ⟨0,4,25,28⟩,
  ⟨1,9,18,27⟩,
  ⟨0,2,29,30⟩,
  ⟨3,5,9,14⟩,
  ⟨0,4,25,28⟩,
  ⟨1,5,24,29⟩,
  ⟨0,2,29,30⟩,
  ⟨5,10,23,25⟩,
  ⟨3,13,22,25⟩,
  ⟨1,5,24,29⟩,
  ⟨0,8,19,26⟩,
  ⟨5,10,23,25⟩,
  ⟨0,9,16,24⟩,
  ⟨1,13,19,30⟩,
  ⟨0,4,25,28⟩,
  ⟨2,12,23,24⟩,
  ⟨0,8,19,26⟩,
  ⟨1,5,24,29⟩,
  ⟨0,4,25,28⟩,
  ⟨3,5,9,14⟩,
  ⟨0,2,29,30⟩,
  ⟨1,8,17,25⟩
]

/-- A proof obligation for every coordinate hyperplane, checked using kernel reduction. -/
theorem certificate : ∀ a : Fin 32, ∀ e : Bool,
    a.val = 0 ∨ Valid 5 9 3 a.val e (witnessAt rows a.val e) := by
  intro a e
  fin_cases a <;> cases e <;> decide

/-- Extract a mathematical witness; no reliance on the generator's output status. -/
theorem exists_witness (a : Fin 32) (ha : a.val ≠ 0) (e : Bool) :
    ∃ w : Quad, Valid 5 9 3 a.val e w := by
  exact ⟨witnessAt rows a.val e, (certificate a e).resolve_left ha⟩

end GoldStrongD.Certificates.N5I3
