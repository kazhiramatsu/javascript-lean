import Test262PrimitivePairLaws
import Test262SymbolData

/-! Symbol(obj) supplies a string hint, even if the first usable
conversion result is undefined. The input was an object, so the
description is the text "undefined" in this case. Exhaustion and a
user exception have distinct outcomes and neither allocates a symbol. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolConversion
open Objects PrimitivePair
open Values (Text Datum)
open SymbolRegistryScript (stringify)

inductive Result where
  | created (text : Text)
  | typeError | harness
  deriving Repr, Lean.ToExpr

def result (out : Reply) : Option Result :=
  match out.1 with
  | .typeError => some .typeError
  | .throwValue (.object i) => do
    let (.normal (.object ctor),_) ← read out.2 i (PrimitiveHome.key "constructor") | none
    if ctor = 5 then return .harness else none
  | .normal (.primitive d) => do
    let .ok s ← stringify .current (.primitive d) | none
    return .created s
  | _ => none

inductive Converted : Reply → Result → Prop where
  | text : stringify .current (.primitive d) = some (.ok s) →
      Converted (.normal (.primitive d),h) (.created s)
  | exhausted : Converted (.typeError,h) .typeError
  | thrown : Get (fun _ _ _ t => (.typeError,t)) h i (PrimitiveHome.key "constructor") (.object i)
      2 (.normal (.object 5),u) → Converted (.throwValue (.object i),h) .harness

theorem converted (ok : result out = some r) : Converted out r := by
  obtain ⟨c,h⟩ := out
  cases c with
  | typeError => cases ok;exact .exhausted
  | normal v =>
    cases v with
    | primitive d =>
      obtain ⟨x,hit,rest⟩ := Assign.bind_some_iff.mp ok
      cases x with
      | ok => cases rest;exact .text hit
      | error => cases rest
    | _ => cases ok
  | throwValue e =>
    cases e with
    | object i =>
      obtain ⟨⟨x,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
      cases x with
      | normal v =>
        cases v with
        | object id =>
          change (if id = 5 then some Result.harness else none) = some r at rest
          split at rest
          next eq => cases eq;cases rest;exact .thrown (get_iff.mpr hit)
          · cases rest
        | _ => cases rest
      | _ => cases rest
    | _ => cases ok

theorem object_undefined (h : PrimitivePair.World) :
    result (.normal .undef,h) = some (.created (Assignments.ascii "undefined")) := rfl

inductive Expected where
  | normal
  | description (expected : Datum)
  | typeError | harness
  deriving Repr, Lean.ToExpr

def Expected.matches : Expected → Result → Bool
  | .normal,.created _ | .typeError,.typeError | .harness,.harness => true
  | .description expected,.created s => Harness.same (.text s) expected
  | _,_ => false

def Result.after (hist : Symbols.Journal) : Result → Symbols.Journal
  | .created s => .create (some s) :: hist
  | _ => hist

def ReadDescription (pool : Symbols.Pool) (i : SymbolId) (s : Text) : Prop :=
  Get (SymbolPrototype.getterCall pool) (SymbolPrototype.withBox i)
    SymbolPrototype.wrapperId SymbolPrototype.Member.description.key (.symbol i) 2
    (.normal (.primitive (.text s)),SymbolPrototype.withBox i)

def Issued (prior : Symbols.Pool) (hist : Symbols.Journal) (r : Result) : Prop :=
  match r with
  | .created s =>
    let pool := Symbols.replay prior (r.after hist)
    ∃ i, Symbols.find (.localId hist.length (some s)) pool = some i ∧
      (∀ x j, Symbols.find x (Symbols.replay prior hist) = some j → j ≠ i) ∧
      ReadDescription pool i s
  | _ => r.after hist = hist

theorem issued (earlier : Symbols.Earlier prior) (hist : Symbols.Journal) (r : Result) :
    Issued prior hist r := by
  cases r with
  | created s =>
    have ready := Symbols.creates_fresh earlier hist (some s)
    have text := Symbols.resolved_description (x:=.allocated (.localId hist.length (some s)))
      (h:=Symbols.replay prior (.create (some s) :: hist)) ready.1
    have read := SymbolPrototype.getter_primitive (Symbols.replay prior (.create (some s) :: hist))
      (Symbols.next (Symbols.replay prior hist))
    rw [text] at read
    exact ⟨_,ready.1,ready.2,read⟩
  | _ => rfl

structure Block where
  pair : Pair
  initial : Text
  expected : Expected
  log : Text
  deriving Repr, Lean.ToExpr

def Block.out (b : Block) := run b.pair (start b.pair b.initial) .string

def Block.check (b : Block) :=
  match result b.out with
  | some r => b.expected.matches r && decide (b.out.2.extra.text = b.log)
  | none => false

abbrev Program := List Block
def check (p : Program) := !p.isEmpty && p.all Block.check

structure Executed (prior : Symbols.Pool) (hist : Symbols.Journal)
    (b : Block) (out : Reply) (r : Result) : Prop where
  calls : Conversion.Exotic.Converts (ops b.pair) Symbols.Constant.toPrimitive.id
    (start b.pair b.initial) (some .string) (.object 1) out
  conversion : Converted out r
  registry : Issued prior hist r
  observed : b.expected.matches r = true
  log : out.2.extra.text = b.log

inductive Runs (prior : Symbols.Pool) : Symbols.Journal → Program → Prop where
  | nil : Runs prior hist []
  | cons : Executed prior hist b out r → Runs prior (r.after hist) bs → Runs prior hist (b :: bs)

theorem runs (earlier : Symbols.Earlier prior) (ok : p.all Block.check = true) :
    Runs prior hist p := by
  induction p generalizing hist with
  | nil => exact .nil
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true,Block.check] at ok
    cases hit : result b.out with
    | none =>
      rw [hit] at ok
      cases ok.1
    | some r =>
      rw [hit,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .cons ⟨converts (ready _ _) .string,converted hit,issued earlier _ _,ok.1.1,ok.1.2⟩
        (ih ok.2)

def Verified (p : Program) : Prop :=
  p.isEmpty = false ∧ ∀ prior, Symbols.Earlier prior → Runs prior [] p

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,fun _ prior => runs prior ok.2⟩

end JsProof.Test262.SymbolConversion
