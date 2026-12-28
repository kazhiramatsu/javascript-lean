import Test262TryForInLaws
import Test262TryLoopSafety
import Test262ThrowArrayOperand
import Test262ThrowAliasReference

/-!
Initial array exotics are produced by actual zero-length construction and three writes. Enumerating own and inherited keys must produce exactly 0, 1, 2. Body code has access to the separate Script store; its only heap read requires an own string data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryForIn
open JsProof.Values (Text)
open ConcatScripts (Realm)
open GeneratorMeta (unpack repack)
open TryLoop (Stmt Store Code Scope compile Monitored)

structure Context where
  array : Nat
  heap : Realm
  keys : List Text

def indices : List Text := [[48],[49],[50]]

def Context.Valid (ctx : Context) :=
  Objects.ForIn.Walk Objects.ForIn.still ctx.heap (Objects.ForIn.start ctx.array)
    ctx.keys ctx.heap ∧ ctx.keys = indices

def prepare (xs : ThrowArray.Triple) : Option Context := do
  let (i,h) ← ThrowArray.setup xs ConcatScripts.initial
  let (ks,_) ← Objects.ForIn.run Objects.ForIn.still 64 h (Objects.ForIn.start i)
  guard (ks = indices)
  pure ⟨i,h,ks⟩

theorem prepared {xs ctx} (ok : prepare xs = some ctx) :
    ThrowArray.Built xs ConcatScripts.initial ctx.array ctx.heap ∧ ctx.Valid := by
  obtain ⟨⟨i,h⟩,a,ok⟩ := unpack ok
  obtain ⟨⟨ks,t⟩,b,ok⟩ := unpack ok
  obtain ⟨_,cond,last⟩ := unpack ok
  cases last
  have walk := Objects.ForIn.sound b
  cases walk.unchanged
  unfold guard at cond
  split at cond
  · exact ⟨ThrowArray.setup_iff.mp a,walk,by assumption⟩
  · cases cond

def fetch (ctx : Context) (k : Text) : Option Text := do
  let obj ← ctx.heap.node ctx.array
  let .data (.primitive (.text x)) .. ← obj.own (.string k) | none
  pure x

theorem fetch_read {ctx k x} (ok : fetch ctx k = some x) :
    Objects.Get SearchEffects.total ctx.heap ctx.array (.string k)
      (.object ctx.array) 1 (.normal (ThrowArray.str x),ctx.heap) := by
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨d,own,tail⟩ := unpack ok
  cases d with
  | data v =>
    cases v with
    | primitive item =>
      cases item with
      | text => cases tail;exact TryFlow.data_read node own _
      | _ => cases tail
    | _ => cases tail
  | _ => cases tail

inductive Suite where
  | statements (p : Stmt)
  | trigger (target exception : Text)
  deriving Lean.ToExpr

def Suite.run (b : Suite) (ctx : Context) (scope : Scope) : Body Store TryLoop.Value :=
    fun k s => do
  let t := s.put (.x 0) (.text k)
  match b with
  | .statements p => compile p scope t
  | .trigger want msg =>
    let value ← fetch ctx k
    let w := {t with compared := t.compared+1}
    if value = want then pure (.thrown (.text msg),w)
    else pure (.normal (some .undef),w)

theorem assignment (p : Stmt) (ctx : Context) (scope : Scope) (k : Text) (s : Store) :
    (s.put (.x 0) (.text k)).get (.x 0) = some (.text k) ∧
    (Suite.statements p).run ctx scope k s =
      compile p scope (s.put (.x 0) (.text k)) := ⟨TryLoop.read_back ..,rfl⟩

theorem triggered {ctx k target msg scope s t}
    (hit : (Suite.trigger target msg).run ctx scope k s = some (.thrown (.text msg),t)) :
    fetch ctx k = some target ∧ t.get (.x 0) = some (.text k) := by
  obtain ⟨x,read,ok⟩ := unpack hit
  split at ok
  · rename_i eq
    cases ok
    rw [eq] at read
    exact ⟨read,TryLoop.read_back ..⟩
  · cases ok

theorem Suite.safe (b : Suite) (ctx : Context) (scope : Scope) (k : Text) :
    TryLoop.Safe (b.run ctx scope k) := by
  intro s r hit
  cases b with
  | statements p => exact TryLoop.monitored p scope (s.put (.x 0) (.text k)) r hit
  | trigger =>
    obtain ⟨_,_,ok⟩ := unpack hit
    split at ok <;> cases ok <;> exact Nat.le_refl _

end JsProof.Test262.TryForIn
