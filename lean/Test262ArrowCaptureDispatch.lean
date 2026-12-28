import Test262ArrowCaptureConstruct

/-!
Each call evaluates the receiver property. For explicit call, apply and
bind dispatch, look up the selected built-in through Function.prototype.
Bind allocates a wrapper. No dispatch mode replaces the saved lexical owner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

def boundFunction := fn 1 "bound " 1

def Dispatch.lookup : Dispatch → Option (String × ObjectId)
  | .method => none
  | .apply => some ("apply",2)
  | .call => some ("call",3)
  | .bind => some ("bind",4)

def Dispatch.finish (h : Store) : Dispatch → Store
  | .bind => (h.allocate boundFunction).2
  | _ => h

theorem bound_fresh (h : Store) :
    ∃ i, h.node i = none ∧ (Dispatch.bind.finish h).node i = some boundFunction ∧
      boundFunction.own (key "prototype") = none :=
  ⟨_,h.allocate_fresh _,h.node_allocate _,rfl⟩

def link (h : Store) (i : ObjectId) (x : String) : Option ObjectId := do
  let (.normal (.object j),_) ← Objects.get deny h i (key x) (.object i) 3 | none
  pure j

theorem lookup_link {h i x j}
    (ok : Objects.Get deny h i (key x) (.object i) 3 (.normal (.object j),h)) :
    link h i x = some j := repack (Objects.get_iff.mp ok) rfl

def run (h : Store) (receiver : ObjectId) (other : V) (way : Dispatch) : Option (V × Store) := do
  let i ← link h receiver "af"
  let (f,c) ← h.extra.stored
  guard (i = f)
  match way.lookup with
  | some (method,expected) => guard ((← link h i method) = expected)
  | none => pure ()
  let result ← way.invoke c (.object receiver) other
  pure (result,way.finish h)

structure Active (h : Store) (i : ObjectId) (body : Body) : Prop where
  parent : h.node 1 = some ArrowCapture.parent
  holder : h.node i = some (receiverObject.put (key "af") (.fresh (.object (i+1))))
  arrowFunction : h.node (i+1) = some arrow
  captured : h.extra.stored = some (i+1,closure ⟨.object i,some constructorId⟩ body)

theorem active (other : Bool) (body : Body) :
    Active (finished other body) (createdId other) body := by
  obtain ⟨holder,function,saved,_⟩ := retained other body
  exact ⟨by cases other <;> rfl,holder,function,saved⟩

variable {h : Store} {i : ObjectId} {b : Body}

theorem Active.after (s : Active h i b) (d : Dispatch) : Active (d.finish h) i b := by
  cases d with
  | method | call | apply => exact s
  | bind =>
    exact ⟨Heap.allocate_preserves s.parent _,Heap.allocate_preserves s.holder _,
      Heap.allocate_preserves s.arrowFunction _,s.captured⟩

theorem Active.read (s : Active h i b) :
    Objects.Get deny h i (key "af") (.object i) 3 (.normal (.object (i+1)),h) :=
  ⟨_,.own s.holder (Object.own_put ..),.data⟩

theorem Active.method (s : Active h i b) {way : Dispatch} {x method}
    (selected : way.lookup = some (x,method)) :
    Objects.Get deny h (i+1) (key x) (.object (i+1)) 3 (.normal (.object method),h) := by
  cases way <;> cases selected
  all_goals
    refine ⟨_,.parent s.arrowFunction rfl rfl (.own s.parent ?_),Objects.Read.data (w := true) (e := false) (c := true)⟩ <;> rfl

theorem Active.run (s : Active h i b) (other : V) (way : Dispatch) {v}
    (value : (closure ⟨.object i,some constructorId⟩ b).invoke .undef [] = some v) :
    ArrowCapture.run h i other way = some (v,way.finish h) := by
  refine repack (lookup_link s.read) (repack s.captured (repack (permit rfl) ?_))
  have call := (dispatch (closure ⟨.object i,some constructorId⟩ b) (.object i) other way).trans value
  cases way with
  | method => exact repack call rfl
  | apply =>
    have m := lookup_link (s.method (way := .apply) (x := "apply") (method := 2) rfl)
    exact repack m (repack (permit rfl) (repack call rfl))
  | call =>
    have m := lookup_link (s.method (way := .call) (x := "call") (method := 3) rfl)
    exact repack m (repack (permit rfl) (repack call rfl))
  | bind =>
    have m := lookup_link (s.method (way := .bind) (x := "bind") (method := 4) rfl)
    exact repack m (repack (permit rfl) (repack call rfl))

def methods (h : Store) (i : ObjectId) (other : V) : List Dispatch → Option Store
  | [] => some h
  | way::ways => do
    let (v,t) ← run h i other way
    guard (v = .object i)
    methods t i other ways

theorem Active.sequence (s : Active h i .receiver) (other : V) (ways : List Dispatch) :
    ∃ u, methods h i other ways = some u ∧ Active u i .receiver := by
  induction ways generalizing h with
  | nil => exact ⟨h,rfl,s⟩
  | cons way rest ih =>
    obtain ⟨u,next,kept⟩ := ih (s.after way)
    exact ⟨u,repack (s.run other way (v := .object i) rfl) (repack (permit rfl) next),kept⟩

theorem Active.new_target (s : Active h i (.conditional yes no)) (other : V) (way : Dispatch) :
    ArrowCapture.run h i other way = some (num yes,way.finish h) :=
  s.run other way rfl

end JsProof.Test262.ArrowCapture
