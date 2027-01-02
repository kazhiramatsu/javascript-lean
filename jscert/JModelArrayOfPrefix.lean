import JModelArrayOfVM

/-!
The write-only prefix omits the length assignment. It can be split
before any argument and all further definitions use the resulting heap.
Once a definition throws, changing the suffix of the write phase cannot
affect its site, exception value or heap. Constructor arity remains fixed.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayOfVM
open Objects
open Objects.Iteration.ArrayOf (Ops End Site Defined Writes Failed)
open Flow.Linear (Code effect sequence)
variable {S : Type} {h t u : Heap S} {m : Methods S} {ops : Ops S}
  {i k j : Nat} {xs ys : List V} {c : V} {out : End S}

def install (m : Methods S) (i : ObjectId) : Nat → List V → Code (Heap S) Unit
  | _,[] => .done ()
  | k,x::rest => (m.define i k x).bind fun
    | .normal _ => install m i (k+1) rest
    | _ => .blocked "definition did not complete normally"

def Installed (m : Methods S) (i : ObjectId) (h : Heap S) (k : Nat) (xs : List V) (t : Heap S) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (install m i k xs) h)
    (Flow.VM.start (.done ()) t)

theorem installed_iff (ok : Models m ops) :
    Installed m i h k xs t ↔ Defined ops i h k xs t := by
  rw [Installed,Flow.Linear.trace_iff]
  constructor
  · intro chain
    induction xs generalizing k h with
    | nil => cases chain; exact .done
    | cons x rest ih =>
      rw [install,sequence,ok.define] at chain
      cases first : ops.define h i k x with
      | none => rw [first] at chain; cases chain
      | some r =>
        obtain ⟨status,mid⟩ := r
        rw [first] at chain
        cases status with
        | normal a => cases a; exact .step first (ih chain)
        | _ => cases chain
  · intro all
    induction all with
    | done => rfl
    | step first _ ih => rw [install,sequence,ok.define,first]; exact ih

theorem append (ok : Models m ops) :
    Installed m i h k (xs ++ ys) t ↔
      ∃ u, Installed m i h k xs u ∧ Installed m i u (k+xs.length) ys t := by
  rw [installed_iff ok]
  induction xs generalizing h k with
  | nil =>
    constructor
    · intro proof
      exact ⟨h,(installed_iff ok).mpr .done,(installed_iff ok).mpr proof⟩
    · rintro ⟨u,before,after⟩
      cases (installed_iff ok).mp before
      exact (installed_iff ok).mp after
  | cons x rest ih =>
    rw [List.cons_append,List.length_cons,← Nat.add_assoc,Nat.add_right_comm k rest.length 1]
    constructor
    · intro all
      cases all with
      | step first tail =>
        obtain ⟨u,earlier,later⟩ := ih.mp tail
        exact ⟨u,(installed_iff ok).mpr (.step first ((installed_iff ok).mp earlier)),later⟩
    · rintro ⟨u,earlier,later⟩
      cases (installed_iff ok).mp earlier with
      | step first tail =>
        exact .step first (ih.mpr ⟨u,(installed_iff ok).mpr tail,later⟩)

def Completed (m : Methods S) (i : ObjectId) (h : Heap S) (k : Nat) (xs : List V) (out : End S) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (write m i k xs) h)
    (Flow.VM.start (.done (out.site,out.status)) out.heap)

theorem completed_iff (ok : Models m ops) : Completed m i h k xs out ↔ Writes ops i h k xs out :=
  Flow.Linear.trace_iff.trans (by rw [write_effect ok]; exact packed.trans Iteration.ArrayOf.write_iff)

theorem failed (ok : Models m ops) (done : Completed m i h k xs out)
    (atKey : out.site = .index j) :
    ∃ before x tail z r, xs = before ++ x::tail ∧ j = k+before.length ∧
      Installed m i h k before z ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (m.define i j x) z)
        (Flow.VM.start (.done r) out.heap) ∧ Failed r out.status ∧
      ∀ suffix, Completed m i h k (before ++ x :: suffix) out := by
  obtain ⟨before,x,tail,z,r,split,pos,prior,bad,abrupt⟩ :=
    ((completed_iff ok).mp done).interrupted atKey
  refine ⟨before,x,tail,z,r,split,pos,(installed_iff ok).mpr prior,
    Flow.Linear.trace_iff.mpr ((ok.define ..).trans bad),abrupt,?_⟩
  intro suffix
  apply (completed_iff ok).mpr
  clear done split
  induction prior with
  | done =>
    cases out
    dsimp only at atKey bad abrupt pos
    cases atKey
    cases pos
    rcases abrupt with ⟨rfl,eq⟩ | ⟨e,rfl,eq⟩
    · cases eq; exact .rejected bad
    · cases eq; exact .thrown bad
  | step first rest ih =>
    refine .step first (ih ?_ bad)
    rw [List.length_cons,← Nat.add_assoc] at pos
    rw [pos,Nat.add_right_comm]

end JsProof.JSCert.Registered.ArrayOfVM
