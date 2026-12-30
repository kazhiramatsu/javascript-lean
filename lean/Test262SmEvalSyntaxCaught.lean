import Test262HarnessSelfAtom
import Test262EvalResultTransfer
import ObjectAssignPlan

/-!
Reusable syntax assertion sequence. The evaluator cannot turn an unsupported inner grammar or a closed string permission gate into SyntaxError. The thrower's new object inherits the constructor used by the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCaught
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def syntaxObject : Object := {prototype := some 13}

def Ready (h : World) := h.node 13 = some (HarnessSelf.back 12 5)

theorem initial : Ready HarnessSelf.initial := rfl

def next (h : World) := (h.allocate syntaxObject).2

def raise : Action := fun h => some (.thrown (.object h.nodes.length),next h)

def catchError (id : Nat) : TryCatch.Handler := fun x h => do
  let .object j := x | none
  let (.normal v,t) ← get TryCatch.calls h j (key "constructor") x 2 | none
  if HarnessSelf.equal v (.object id) then return (.returned .undef,t)
  HarnessSelf.failWith (ascii "unexpected constructor") t

theorem Ready.after (ok : Ready h) : Ready (next h) :=
  Heap.allocate_preserves ok syntaxObject

theorem Ready.lookup (ok : Ready h) :
    Get TryCatch.calls (next h) h.nodes.length (key "constructor") (.object h.nodes.length) 2
      (.normal (.object 12),next h) :=
  ⟨some ⟨13,.fresh (.object 12)⟩,.parent (h.node_allocate syntaxObject) rfl rfl (.own ok.after rfl),.data⟩

def Checked (h t : World) :=
  h.node h.nodes.length = none ∧
  t.node h.nodes.length = some syntaxObject ∧
  Get TryCatch.calls t h.nodes.length (key "constructor") (.object h.nodes.length) 2
    (.normal (.object 12),t) ∧
  TryFlow.Execution .undef raise (some (catchError 12)) none h (.returned .undef,t) ∧
  t = next h

theorem Ready.caught (ok : Ready h) : Checked h (next h) := by
  have success : catchError 12 (.object h.nodes.length) (next h) =
      some (.returned .undef,next h) := by
    simp only [catchError]
    rw [get_iff.mp ok.lookup];rfl
  exact ⟨h.allocate_fresh syntaxObject,h.node_allocate syntaxObject,ok.lookup,
    TryFlow.caught (x:=Objects.Value.object h.nodes.length) (t:=next h) rfl success,rfl⟩

theorem Ready.different {id : Nat} (ok : Ready h) (other : id ≠ 12) :
    catchError id (.object h.nodes.length) (next h) ≠ some (.returned .undef,next h) := by
  simp only [catchError]
  have no : HarnessSelf.equal (.object 12) (.object id) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact other (Objects.Value.object.inj ((HarnessSelf.same_iff _ _).mp yes)).symm
  rw [get_iff.mp ok.lookup]
  simp only [Option.bind_eq_bind,Option.bind_some,no,Bool.false_eq_true,↓reduceIte]
  intro bad
  unfold HarnessSelf.failWith at bad
  obtain ⟨⟨_,_⟩,_,e⟩ := Assign.bind_some_iff.mp bad
  cases e

inductive Checks : Nat → World → World → Prop where
  | zero : Checks 0 h h
  | succ (head : Checked h m) (tail : Checks n m t) : Checks (n+1) h t

theorem Ready.many (ok : Ready h) (n : Nat) : ∃ t, Checks n h t := by
  induction n generalizing h with
  | zero => exact ⟨h,.zero⟩
  | succ n ih =>
    obtain ⟨t,rest⟩ := ih ok.after
    exact ⟨t,.succ ok.caught rest⟩

theorem Checks.state (steps : Checks n h t) :
    t.nodes.length = h.nodes.length+n ∧ t.extra = h.extra ∧
    ∀ i o, h.node i = some o → t.node i = some o := by
  induction steps with
  | zero => exact ⟨rfl,rfl,fun _ _ seen => seen⟩
  | succ head _ ih =>
    obtain ⟨_,_,_,_,rfl⟩ := head
    exact ⟨by
      rw [ih.1,next,Heap.allocate]
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.succ_add,Nat.add_succ],
      ih.2.1,fun i o seen => ih.2.2 i o (Heap.allocate_preserves seen syntaxObject)⟩

abbrev Probe := Text → Bool

def engine (invalid : Probe) : EvalResult.Engine Unit World where
  parse s := if invalid s then some .syntaxError else none
  eval _ _ _ _ := none

def Rejected (invalid : Probe) (s : Text) :=
  ∀ caller direct (h : World),
    EvalResult.Performs (engine invalid) true ⟨caller,direct⟩ (.primitive (.text s)) h .syntaxError h

theorem rejected_iff {invalid : Probe} {s : Text} : invalid s = true ↔ Rejected invalid s := by
  constructor
  · intro yes caller direct h
    exact .invalid (text:=s) rfl rfl (by simp only [engine,yes,↓reduceIte])
  · intro ok
    have step := ok true false HarnessSelf.initial
    generalize err : EvalResult.Completion.syntaxError = c at step
    cases step with
    | identity _ => cases err
    | empty => cases err
    | invalid value openGate syntaxChecked =>
      cases value
      change (if invalid s then some (EvalResult.Decoded.syntaxError : EvalResult.Decoded Unit)
        else none) = some .syntaxError at syntaxChecked
      split at syntaxChecked
      · assumption
      · cases syntaxChecked
    | complete _ _ _ run => cases run

theorem closed (site : EvalResult.Site) (h s invalid) :
    EvalResult.perform (engine invalid) false site (.primitive (.text s)) h = none := rfl

end JsProof.Test262.SmCaught
