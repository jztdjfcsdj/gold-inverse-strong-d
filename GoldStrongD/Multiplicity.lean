import GoldStrongD.MainHigh

/-! R11 §2.7: no more than 24 ordered representations of a four-element plane.
The proof uses a map into the product of the plane set and permutations of
Fin 4. UNVERIFIED. -/
namespace GoldStrongD.Multiplicity
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [Module (ZMod 2) K]
noncomputable section

 def planes (J : K → K) (A : Set K) (c : K) : Finset (Finset K) := by
  classical
  exact Finset.univ.powerset.filter fun P => P.card=4 ∧
    (∀ x ∈ P, x∈A) ∧ (∑ x∈P,x)=0 ∧ (∑ x∈P,J x)=c

 theorem planes_card (J : K → K) (A : Set K) (c : K) :
    (planes J A c).card=representationCount J A c := rfl

 theorem mem_planes (J : K → K) (A : Set K) (c : K) (P : Finset K) :
    P ∈ planes J A c ↔ P.card=4 ∧ (∀ x ∈ P,x∈A) ∧
      (∑ x∈P,x)=0 ∧ (∑ x∈P,J x)=c := by
  classical
  simp [planes]

 def tuple (a b c d : K) : Fin 4 → K := ![a,b,c,d]

 theorem tuple_inj {a b c d : K} (hd : DistinctFour a b c d) :
    Function.Injective (tuple a b c d) := by
  rcases hd with ⟨hab,hac,had,hbc,hbd,hcd⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [tuple] <;> aesop

 def planeOf (v : Fin 4 → K) : Finset K := by
  classical
  exact Finset.univ.image v

 theorem planeOf_card {v : Fin 4 → K} (hv : Function.Injective v) : (planeOf v).card=4 := by
  classical
  simp [planeOf,Finset.card_image_of_injective _ hv]

 theorem planeOf_mem (v : Fin 4 → K) (x : K) : x ∈ planeOf v ↔ ∃ i, v i=x := by
  classical
  simp [planeOf]

 theorem planeOf_sum {v : Fin 4 → K} (hv : Function.Injective v) (f : K → K) :
    (∑ x ∈ planeOf v, f x)=∑ i : Fin 4, f (v i) := by
  classical
  unfold planeOf
  rw [Finset.sum_image (fun _ _ _ _ h => hv h)]

 def label (P : Finset K) (h : P.card=4) : P ≃ Fin 4 := Finset.equivFinOfCardEq h

 def enumeration {v : Fin 4 → K} (hv : Function.Injective v) : Fin 4 ≃ planeOf v :=
  Equiv.ofBijective (fun i => ⟨v i,(planeOf_mem v _).mpr ⟨i,rfl⟩⟩) (by
    constructor
    · intro i j h; exact hv (congrArg Subtype.val h)
    · intro x
      obtain ⟨i,hi⟩ := (planeOf_mem v x.val).mp x.property
      exact ⟨i,Subtype.ext hi⟩)

/-- The order code is a permutation, not an arbitrary 4^4 labeling. -/
 def orderCode {v : Fin 4 → K} (hv : Function.Injective v) : Equiv.Perm (Fin 4) :=
  (enumeration hv).trans (label (planeOf v) (planeOf_card hv))

 theorem card_le_24 {D : Type*} [Fintype D] (J : K → K) (A : Set K) (c : K)
    (v : D → Fin 4 → K) (hinj : Function.Injective v)
    (hd : ∀ d, Function.Injective (v d))
    (hm : ∀ d, planeOf (v d) ∈ planes J A c) :
    Fintype.card D ≤ 24*representationCount J A c := by
  classical
  let f : D → (planes J A c) × Equiv.Perm (Fin 4) :=
    fun d => (⟨planeOf (v d),hm d⟩,orderCode (hd d))
  have hf : Function.Injective f := by
    intro d e h
    have hP : planeOf (v d)=planeOf (v e) := congrArg (fun z => z.1.val) h
    have hperm : orderCode (hd d)=orderCode (hd e) := congrArg Prod.snd h
    apply hinj
    funext i
    have hi : (orderCode (hd d)) i=(orderCode (hd e)) i := congrArg (fun p : Equiv.Perm (Fin 4) => p i) hperm
    have aux (P Q : Finset K) (hP : P.card=4) (hQ : Q.card=4)
        (x : P) (y : Q) (he : P=Q) (hp : label P hP x=label Q hQ y) : x.val=y.val := by
      subst Q
      exact congrArg Subtype.val ((label P hP).injective hp)
    exact aux _ _ (planeOf_card (hd d)) (planeOf_card (hd e))
      (enumeration (hd d) i) (enumeration (hd e) i) hP hi
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod,Fintype.card_perm,planes_card,mul_comm, show (4 : ℕ).factorial = 24 by decide] using h

end
end GoldStrongD.Multiplicity
