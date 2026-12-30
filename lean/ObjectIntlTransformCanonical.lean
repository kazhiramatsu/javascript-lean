import ObjectIntlTransformNormalize

/-!
Connect one complete transform extension to the shared canonicalization
machine. A lookalike inside private use is excluded. The helper reconstructs
the transformed language but does not reorder transform fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Transform
open Values (Text)
open TagOrder (Parts Keyword guarded)
open TagAlias (Verdict Invoked)
open Options (ascii)

theorem all_fields {xs : Parts} (yes : xs.all Language.field = true) :
    TagOrder.span Language.field xs = (xs,[]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at yes
    rw [TagOrder.span,ite_eq_left yes.1,ih yes.2]

theorem one {service xs answer} (nonempty : xs ≠ []) (yes : xs.all Language.field = true)
    (ok : render service xs = some answer) :
    TagOrder.extensions (rules service) ([116]::xs) = some ([116]::answer) := by
  rw [TagOrder.extensions,List.length_cons,TagOrder.sections]
  rw [ite_eq_right (show [116] ≠ ascii "x" from by decide),all_fields yes]
  have block : TagOrder.block (rules service) [116] xs = some answer := ok
  dsimp only
  rw [show guard (xs ≠ []) = some () from ite_eq_left nonempty,block]
  have empty : TagOrder.sections (rules service) xs.length [] = some ⟨[],[]⟩ := by
    cases xs.length <;> rfl
  rw [empty]
  change some (TagOrder.Rest.render ⟨[⟨[116],answer⟩],[]⟩) = _
  change some ([116]::((answer ++ []) ++ [])) = _
  rw [List.append_nil,List.append_nil]

def transform (service : Bool) (s : Text) : Option Text := do
  guard (TagOrder.admitted s)
  let [116]::xs := (TagOrder.prepare s).2 | none
  guard (xs ≠ [] ∧ xs.all Language.field = true)
  let data ← render service xs
  let root := TagOrder.canonicalBase (TagOrder.prepare s).1
  return {root with tail:=TagOrder.sort id root.tail ++ ([116]::data)}.render

structure Normal (service : Bool) (s t : Text) : Prop where
  spelling : TagOrder.Canonical (rules service) s t
  extension : ∃ xs result, (TagOrder.prepare s).2 = [116]::xs ∧
    xs.all Language.field = true ∧ Rendered service xs result ∧ Necessary .separated xs ∧
    (let root := TagOrder.canonicalBase (TagOrder.prepare s).1
     t = {root with tail:=TagOrder.sort id root.tail ++ ([116]::result)}.render)

theorem normal {service s t} (ok : transform service s = some t) : Normal service s t := by
  rw [transform] at ok
  obtain ⟨ready,body⟩ := guarded ok
  split at body
  next xs initial =>
    obtain ⟨⟨nonempty,valid⟩,rest⟩ := guarded body
    obtain ⟨result,printed,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    have full := rendered printed
    obtain ⟨b,_,_,source,_⟩ := full.proof
    refine ⟨TagOrder.canonicalized ?_,_,_,initial,valid,full,source.legal,rfl⟩
    rw [TagOrder.canonical,show guard (TagOrder.admitted s = true) = some () from ite_eq_left ready]
    dsimp only
    rw [initial,one nonempty valid printed]
    rfl
  next => cases body

def resolve (s : Text) : Option Verdict :=
  if invalid s then some .range else (transform true s).map Verdict.name

def successful (s t : Text) :=
  decide (transform false t = some t) && decide (resolve s = some (.name t))

structure Success (s t : Text) : Prop where
  reference : Normal false t t
  current : Normal true s t
  invocation : Invoked resolve s (.name t)
  result : TagOrder.ListResult t

theorem success {s t} (ok : successful s t = true) : Success s t := by
  rw [successful,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨ref,seen⟩ := ok
  have current := seen
  rw [resolve] at current
  split at current
  next => cases current
  next =>
    cases h : transform true s with
    | none => rw [h] at current;cases current
    | some answer =>
      rw [h] at current;cases current
      exact ⟨normal ref,normal h,TagAlias.invoked (normal h).spelling.string seen,TagOrder.one _⟩

theorem failure {s} (ok : invalid s = true) :
    Invalid s ∧ Invoked resolve s .range :=
  ⟨violation ok,TagAlias.invoked (violation ok).allowed (by rw [resolve,ok];rfl)⟩

end JsProof.Objects.Intl.Transform
