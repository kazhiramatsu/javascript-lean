import Test262StackNativeFrame

/-!
Harness nativeErrors.js has three constructor signatures. For the aggregate branch, retain the inner error, dense input array, distinct published errors array and the read at zero. The suppressed pair has two separately created errors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

def array (x : V) := Arrays.build (some 4) 1 [some x]

theorem dense (x : V) :
    Arrays.literal (some 4) [some x] = some (array x) ∧
    (array x).own Assign.lengthKey = some (Arrays.lengthDesc 1 true) ∧
    (array x).own (Assign.indexKey 0) = some (.fresh x) := ⟨rfl,rfl,rfl⟩

def sample := ascii "msg"
def inner := ascii "inner"
def suppressed := ascii "suppressed"

inductive Args where
  | message (f : Family)
  | one (array inner : ObjectId)
  | two (inner suppressed : ObjectId)

def Args.kind : Args → ErrorIdentity.Kind
  | .message f => .basic f
  | .one .. => .aggregate
  | .two .. => .suppressed

def Args.args : Args → List V
  | .message _ => [text sample]
  | .one i _ => [.object i,text sample]
  | .two i j => [.object i,.object j,text sample]

def Args.object (a : Args) (copy : ObjectId) :=
  let head := ErrorRender.make (Target.here.proto a.kind) (some sample)
  match a with
  | .message _ => head
  | .one .. => head.put (varKey "errors") (.data (.object copy) true false true)
  | .two i j => (head.put (varKey "error") (.data (.object i) true false true)).put
      (varKey "suppressed") (.data (.object j) true false true)

def Args.append (h : Store) : Args → Store
  | .one _ i => (place h false (array (.object i))).2
  | _ => h

inductive Prepared (h : Store) : Args → Store → Prop where
  | ordinary (f : Family) : Prepared h (.message f) h
  | aggregate : Made h .error inner i u →
      Prepared h (.one u.nodes.length i) (place u false (array (.object i))).2
  | suppressedError : Made h .error inner i u → Made u .error suppressed j t →
      Prepared h (.two i j) t

theorem MadeEnds {h : Store} (made : Made h f s i u) : Extends h u := by
  have e : u = (place h true (object f s)).2 := congrArg Prod.snd made.birth.symm
  rw [e]; exact .add _ _ _

theorem available (ok : Frame h) (k : ErrorIdentity.Kind) :
    ∃ a u, Prepared h a u ∧ a.kind = k ∧ Frame u ∧ Extends h u := by
  cases k with
  | basic f => exact ⟨_,_,.ordinary f,rfl,ok,.refl _⟩
  | aggregate =>
    have x := make ok .error inner
    exact ⟨_,_,.aggregate x,rfl,x.frame.placed _ _,(MadeEnds x).trans (.add _ _ _)⟩
  | suppressed =>
    have x := make ok .error inner
    have y := make x.frame .error suppressed
    exact ⟨_,_,.suppressedError x y,rfl,y.frame,(MadeEnds x).trans (MadeEnds y)⟩

def Consumed (u : Store) (a : Args) (t : Store) :=
  match a with
  | .one src i => u.node src = some (array (.object i)) ∧
      (∀ call, Get call u src (Assign.indexKey 0) (.object src) 1 (.normal (.object i),u)) ∧
      t.node (u.nodes.length+1) = some (array (.object i)) ∧ src ≠ u.nodes.length + 1
  | .two i j => u.node i = some (object .error inner) ∧
      u.node j = some (object .error suppressed) ∧ i ≠ j
  | .message _ => True

def post (u : Store) (a : Args) := a.append (place u true (a.object (u.nodes.length+1))).2

theorem consumed (p : Prepared h a u) : Consumed u a (post u a) := by
  cases p with
  | ordinary => trivial
  | @aggregate i u made =>
    let o := array (.object i)
    let t := (place u false o).2
    let b := Args.one u.nodes.length i
    let e := b.object (t.nodes.length+1)
    have source : t.node u.nodes.length = some o := ErrorIdentity.place_node _ _ _
    have size : (place t true e).2.nodes.length = t.nodes.length + 1 := by
      change (t.nodes ++ [e]).length = _
      rw [List.length_append];rfl
    have copy := ErrorIdentity.place_node (place t true e).2 false o
    rw [size] at copy
    exact ⟨source,fun _ => ⟨_,.own source rfl,.data⟩,copy,
      Nat.ne_of_lt (Nat.lt_succ_of_lt (Heap.node_lt source))⟩
  | @suppressedError i u j t x y =>
    have id : j = u.nodes.length := congrArg Prod.fst y.birth.symm
    have prior := Heap.node_lt x.node
    exact ⟨(MadeEnds y).keeps _ _ x.node,y.node,id.symm ▸ Nat.ne_of_lt prior⟩

theorem appended (h : Store) (a : Args) : Extends h (a.append h) := by
  cases a with
  | one => exact .add _ _ _
  | _ => exact .refl _

end JsProof.Test262.StackNative
