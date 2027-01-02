import FlowEvalLexicalScope
import FlowEvalTransfer
import Test262EvalLexicalInner

/-!
Reserve the lexical slot before running the initializer. Empty classes
allocate the prototype before the constructor. The outer binding for a
class is mutable, unlike a constant. Restoring the caller's scope keeps
the heap and store effects on both normal and exceptional exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalLexicalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store functions)
open EvalLexical (State Declaration Kind enter leave select)
variable {s t u : State} {caller strict direct flag : Bool} {v e : V}
  {d : Declaration} {name : String}
open EvalLexical (Body initializedState boundValue raw inner)
variable {text : Text} {site : EvalResult.Site} {out : EvalResult.Completion}


open GeneratorMeta (fn link hidden World)

def allocateClass (name : String) : Code World V :=
  .read fun w =>
    (GeneratorMetaComposition.fresh .plain {prototype := some 0,properties :=
      [hidden "constructor" (.object (w.heap.nodes.length+1)) true]}).bind fun p =>
        (GeneratorMetaComposition.fresh .ctor (fn 1 name 0 [link p false])).bind fun f =>
          .done (.object f)

theorem allocateClass_eq (name : String) (w : World) :
    effect (allocateClass name) w = some (EvalLexical.allocateClass w name) := by
  rw [allocateClass,effect,sequence,GeneratorMetaComposition.fresh_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,GeneratorMetaComposition.fresh_eq];rfl

theorem shape {w z : World} (run : Trace (allocateClass name) w v z) :
    ∃ f p, v = .object f ∧ w.heap.node f = none ∧
      z.heap.node f = some (fn 1 name 0 [link p false]) ∧
      z.heap.node p = some {prototype := some 0,properties :=
        [hidden "constructor" (.object f) true]} := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj
    ((allocateClass_eq ..).symm.trans (trace_iff.mp run)))
  exact EvalLexical.classShape w name

def initializer (d : Declaration) : Code State V :=
  match d.kind with
  | .mutable none => .done .undef
  | .mutable (some n) => .done (num n)
  | .constant => .done (.primitive .null)
  | .classDecl => realm.lift id (functions.lift id (allocateClass d.name))

theorem initializer_eq (d : Declaration) (s : State) :
    effect (initializer d) s = some (EvalLexical.initializer d s) := by
  unfold initializer EvalLexical.initializer
  cases d.kind with
  | mutable value => cases value <;> rfl
  | constant => rfl
  | classDecl =>
    rw [lift_eq,lift_eq,allocateClass_eq];rfl

def establish (d : Declaration) : Code State Unit :=
  .read fun s => (reserve d).bind fun _ =>
    (initializer d).bind fun v => memory.lift id (LexicalInitComposition.install s.next v)

theorem establish_eq (d : Declaration) (s : State) :
    store (establish d) s = EvalLexical.establish s d := by
  rw [establish,store_read,store_prefix (reserve_eq ..),store_continue (initializer_eq ..),
    lift_store,LexicalInitComposition.install_eq,EvalLexical.establish]
  let p := EvalLexical.initializer d (enter s d)
  change (LexicalInit.install s.next p.1 p.2.memory).map (memory.put p.2) =
    (LexicalInit.install s.next p.1 p.2.memory >>= fun cells => some {p.2 with memory := cells})
  cases LexicalInit.install s.next p.1 p.2.memory <;> rfl

theorem establishes (s : State) (d : Declaration) :
    Trace (establish d) s () (initializedState s d) :=
  store_trace.mpr ((establish_eq ..).trans (EvalLexical.establishes s d))

theorem initialized (s : State) (d : Declaration) (strict : Bool) :
    let t := initializedState s d
    Trace (establish d) s () t ∧ Trace (observe strict false d.name) t (.normal (boundValue s d)) t ∧
      ∀ m, ¬Trace (LexicalInitComposition.install s.next .undef) t.memory () m := by
  obtain ⟨read,once⟩ := EvalLexical.new_binding s d strict
  refine ⟨establishes s d,observe_iff.mpr read,?_⟩
  intro m hit
  rw [Trace,store_trace,LexicalInitComposition.install_eq,once] at hit
  cases hit

def restore (s : State) (result : EvalResult.Completion) : Code State EvalResult.Completion :=
  .read fun t => .write (leave s t) (.done result)

def emit : EvalTransfer.Compiler Body State := fun _ strict b =>
  .read fun s =>
    if b.early then
      (reserve b.decl).bind fun _ => (observe strict true b.decl.name).bind (restore s)
    else (establish b.decl).bind fun _ => restore s (raw b.directive)

theorem emit_eq (direct strict : Bool) (b : Body) (s : State) :
    effect (emit direct strict b) s = EvalLexical.evaluate direct strict b s := by
  unfold emit EvalLexical.evaluate
  rw [effect]
  cases b.early with
  | false =>
    rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,resume,establish_eq]
    apply continue_eq;intro _;rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,resume,reserve_eq]
    dsimp only [Option.bind,Bind.bind]
    rw [sequence,observe_eq];rfl

theorem modeled : EvalTransfer.Models EvalLexical.engine emit := emit_eq

def invoke (site : EvalResult.Site) (text : Text) :=
  EvalTransfer.perform EvalLexical.engine emit true site (.primitive (.text text))

theorem invoke_eq (site : EvalResult.Site) (text : Text) (s : State) :
    effect (invoke site text) s = EvalLexical.invoke s site text :=
  EvalTransfer.perform_eq modeled ..

theorem invoke_iff : Trace (invoke site text) s out t ↔
    ∃ p result, inner text = some p ∧ EvalLexical.Recovered text p ∧
      Trace (emit site.direct (site.strict p.directive) p) s result t ∧
      out = EvalResult.transfer result := by
  rw [Trace,trace_iff,invoke_eq,EvalLexical.invoke_iff]
  apply exists_congr;intro p
  apply exists_congr;intro result
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (by rw [Trace,trace_iff,emit_eq]) Iff.rfl))

end JsProof.Test262.EvalLexicalComposition
