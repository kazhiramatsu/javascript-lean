import Test262DynamicStreamsProgram

/-!
Tie all observations to the caller and three supplied dependencies. Cases have different mandatory harnesses and separate proof goals. The timing theorem quantifies over the projected order of publication and subscription at each participating reaction. A failed graph parse cannot produce an observable JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Modules (File)
open ModuleDynamic (returned)

def check (f : Form) : List File → Bool
  | [root,a,b,c] => match readSource false f root.source with
    | none => false
    | some p => dependencies root.name a b c p.paths p.values && compatible p f
  | _ => false

structure Completed (f : Form) (strict : Bool) (root a b c : File) (p : Program) : Prop where
  source : readSource strict f root.source = some p
  graph : Graph root.name a b c p.paths p.values
  observations : Observed p f

def Pass (f : Form) (strict : Bool) (files : List File) :=
  ∃ root a b c p, files = [root,a,b,c] ∧ Completed f strict root a b c p

theorem sound {f files} (ok : check f files = true) : ∀ strict, Pass f strict files := by
  intro strict
  match files with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => cases ok
  | [root,a,b,c] =>
    rw [check] at ok
    cases text : readSource false f root.source with
    | none => rw [text] at ok; cases ok
    | some p =>
      rw [text] at ok
      change (_ && _) = true at ok
      rw [Bool.and_eq_true] at ok
      exact ⟨root,a,b,c,p,rfl,both text strict,graph ok.1,all_modes ok.2⟩

theorem Completed.reason {f strict root a b c p} (h : Completed f strict root a b c p) :
    ∃ line ending, Runtime.Lex.Scanned false true (bytes c.source)
      [⟨.word "throw",line⟩,⟨.str p.values.reason,false⟩,⟨.semi,ending⟩] :=
  throwText h.graph.last.parsed

theorem Completed.stopped {strict root a b c p}
    (h : Completed .loop strict root a b c p) (early : Nat → Bool) :
    ∃ x, consume p.values early [] eager = some x ∧
      x.output = [p.values.first,p.values.second] ∧ x.remaining = [.first] ∧
      x.completion = .rejected p.values.error ∧ x.close = true ∧
      loopClient p early = some ⟨.promise 2,[[.scalar .undef]]⟩ := by
  cases h.observations with
  | loop ran => exact ⟨_,ran.stops early,rfl,rfl,rfl,rfl,ran.done early⟩

theorem Completed.iterated {strict root a b c p}
    (h : Completed .generator strict root a b c p) (l r : Schedule) :
    ∃ s, run p.values .loop l.loader = some s ∧ s.buffer.Ordered ∧
      s.buffer.pending = [] ∧ s.buffer.find 2 = some (.reject p.values.error) ∧
      s.closed = true ∧ client p l r = some ⟨.scalar .undef,[[]]⟩ := by
  cases h.observations with
  | generator g done => exact ⟨_,g.completeRun _,g.fifo,g.empty,g.finalResponse,rfl,done _ _⟩

theorem Completed.paired {strict root a b c p}
    (h : Completed .paired strict root a b c p) (l r : Schedule) :
    inspect p.values .direct l p.values = some true ∧
    inspect p.values .explicit r p.values = some true ∧
    client p l r = some ⟨.scalar .undef,[[]]⟩ := by
  cases h.observations with
  | paired left right _ done => exact ⟨left.observed _,right.observed _,done _ _⟩

end JsProof.Test262.DynamicStreams
