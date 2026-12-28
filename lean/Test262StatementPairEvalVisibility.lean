import Test262StatementPairEvalRealm

/-!
Only a function declaration in direct sloppy eval publishes a new fn on the caller's global object. This survives arbitrary admitted suffixes. Let and class declarations change only lexical bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPairEval
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)
open StatementPair (Frame Place Ran)
open ArrowBindings (property)
open EvalResult (Site Engine perform)



theorem lexical {e u : Env} {goal k} (ok : e.declare goal k .mutable = some u) :
    u.target = e.target := by
  unfold Objects.TopLevel.Env.declare at ok
  split at ok
  · cases ok
  · cases goal <;> cases ok <;> rfl

theorem reserved_group {place last e u}
    (ok : StatementPair.reserveGroup place last e = some u) : u.target = e.target := by
  cases last with
  | bindings n =>
    obtain ⟨_,a,r⟩ := unpack ok
    obtain ⟨_,b,c⟩ := unpack r
    exact (lexical c).trans ((lexical b).trans (lexical a))
  | _ => cases ok; rfl

theorem reserved_class {place a e u}
    (ok : StatementPair.reserveClass place a e = some u) : u.target = e.target := by
  cases a with
  | cls => exact lexical ok
  | _ => cases ok; rfl

theorem local_only {e v u}
    (ok : StatementPair.bindFunction (.direct true) e v = some u) : u.target = e.target := by
  obtain ⟨env,dec,init⟩ := unpack ok
  obtain ⟨_,rfl⟩ := StatementPair.initialized init
  exact lexical (u := env) dec

def visible (strict : Bool) (a : StatementPair.Head) (s : Frame) : Option Descriptor :=
  match strict,a with
  | false,.fn => some (.fresh (.object (FunctionNew.ordinary s.heap "fn" 0).1))
  | _,_ => s.env.target.own (key "fn")

theorem prepared {strict p s t}
    (ok : StatementPair.prepare (.direct strict) p s = some t) :
    t.env.target.own (key "fn") = visible strict p.first s := by
  obtain ⟨a,z⟩ := p
  obtain ⟨e₁,h,r⟩ := unpack ok
  obtain ⟨e₂,k,r⟩ := unpack r
  have same := (reserved_group k).trans (reserved_class h)
  cases a with
  | fn =>
    let i := (FunctionNew.ordinary s.heap "fn" 0).1
    let heap := (FunctionNew.ordinary s.heap "fn" 0).2
    change (do
      let e ← StatementPair.bindFunction (.direct strict) e₂ (.object i)
      pure (Frame.mk heap e none)) = some t at r
    obtain ⟨_,bound,r⟩ := unpack r
    cases r
    cases strict with
    | false => exact (StatementPair.global_function (by intro e; cases e) bound).2
    | true => exact congrArg (fun g => g.own (key "fn")) ((local_only bound).trans same)
  | _ =>
    cases r
    cases strict <;> exact congrArg (fun g => g.own (key "fn")) same

theorem unchanged_head {a : StatementPair.Head} {s t} (ok : a.run s = some t) :
    t.env.target = s.env.target := by
  cases a with
  | cls =>
    obtain ⟨_,w,_⟩ := StatementPair.introduced ok
    obtain ⟨_,hit⟩ := StatementPair.initialized w
    rw [hit]
    rfl
  | _ => cases ok; rfl

theorem unchanged_last {s a x t} (ok : StatementPair.Produces s a x t) :
    t.env.target = s.env.target := by
  cases a with
  | bindings => exact (StatementPair.grouped ok.2).2.1
  | array =>
    obtain ⟨_,_,hit,_⟩ := ok
    exact congrArg (fun k => k.env.target) hit
  | _ => exact congrArg (fun k => k.env.target) ok.2

theorem visibility {strict p s v t}
    (run : Ran (.direct strict) p s v t) :
    t.env.target.own (key "fn") = visible strict p.first s := by
  obtain ⟨_,_,_,ready,a,b,_,_⟩ := run.behavior
  rw [unchanged_last b,unchanged_head a]
  exact prepared ready

end JsProof.Test262.StatementPairEval
