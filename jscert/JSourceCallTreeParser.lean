import JSourceCallTreeSyntax

/-!
Check every export, including those in ignored argument positions.
The bound on argument count is the domain of ArgObject.decimal.
The string bound is the one used by the typed expression grammar.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

def read (s : String) := if Nested.fits [s] then Pipe.read s else none

theorem read_iff : read source = some p ↔
    source = p.text ∧ Invariant.Name (Binding.origin p.text).val := by
  have fit := Nested.names_iff ((Pipe.parse_iff [p.text] [p]).mpr rfl)
  constructor
  · unfold read
    split
    · next ok =>
      intro parsed
      have same := (Pipe.read_iff _ _).mp parsed
      rw [same] at ok
      exact ⟨same,fit.mp ok p (.head _)⟩
    · intro bad; cases bad
  · rintro ⟨rfl,name⟩
    have names : Nested.Names [p] := by
      intro q hit
      cases List.mem_singleton.mp hit
      exact name
    rw [read,fit.mpr names]
    exact (Pipe.read_iff _ _).mpr rfl

mutual
def Valid : Code → Prop
  | .input => True
  | .call p args => Invariant.Name (Binding.origin p.text).val ∧ args.length ≤ 10^10 ∧ AllValid args
def AllValid : List Code → Prop
  | [] => True
  | q :: rest => Valid q ∧ AllValid rest
end

mutual
def parse : Text → Option Code
  | .input => some .input
  | .call source args => do
    let p ← read source
    if args.length ≤ 10^10 then return .call p (← parseArgs args)
    else none
def parseArgs : List Text → Option (List Code)
  | [] => some []
  | q :: rest => do
    let p ← parse q
    let ps ← parseArgs rest
    return p :: ps
end

theorem sound :
    (∀ text q, parse text = some q → text = raw q ∧ Valid q) ∧
    (∀ texts args, parseArgs texts = some args → texts = spellings args ∧ AllValid args) := by
  refine mutual_induction ?_ ?_ ?_ ?_
  · intro q h; cases h; exact ⟨rfl,trivial⟩
  · intro src texts ih q h
    rw [parse] at h
    cases item : read src with
    | none => rw [item] at h; cases h
    | some p =>
      simp only [item,bind,Option.bind] at h
      split at h
      · next bound =>
        cases tail : parseArgs texts with
        | none => rw [tail] at h; cases h
        | some args =>
          rw [tail] at h
          cases h
          obtain ⟨rfl,name⟩ := read_iff.mp item
          obtain ⟨rfl,valid⟩ := ih _ tail
          rw [(lengths .undef args).2.2] at bound
          exact ⟨rfl,name,bound,valid⟩
      · cases h
  · intro args h; cases h; exact ⟨rfl,trivial⟩
  · intro text texts first more args h
    rw [parseArgs] at h
    cases item : parse text with
    | none => rw [item] at h; cases h
    | some q =>
      cases tail : parseArgs texts with
      | none => rw [item,tail] at h; cases h
      | some qs =>
        rw [item,tail] at h
        cases h
        obtain ⟨rfl,valid⟩ := first _ item
        obtain ⟨rfl,rest⟩ := more _ tail
        exact ⟨rfl,valid,rest⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.read_iff
#print axioms JsProof.JSCert.Source.CallTree.sound
