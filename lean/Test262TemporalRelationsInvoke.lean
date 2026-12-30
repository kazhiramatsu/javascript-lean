import Test262TemporalRelationsOperand

/-!
Static compare converts its arguments left to right. Prototype
equals resolves the method before evaluating the argument, checks
the receiver's brand after evaluation and converts only the argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)
variable {S : Type} {r : Realm} {s : Signature} {f : Family} {i j k : ObjectId}
  {strict writable : Bool} {m n l u v : Memory S} {a b : Stamp} {x : String}
  {e h : Env} {ds : List Definition} {src : Source} {w t : World S} {q : Query}

inductive InvokedWith (strict : Bool) (r : Realm) (s : Signature) (e : Env)
    (m : Memory S) (q : Query) (a b : Stamp) : ObjectId → ObjectId → Memory S → Prop
  | compare {x y : V} {l u v n : Memory S} {i j : ObjectId} : s.mode = .compare →
      TemporalBuiltin.Resolved strict m.state.heap r.root r.fn s.site.target →
      Evaluated strict r s.family e m q.first a x l →
      Evaluated strict r s.family e l q.second b y u → r.calls r.fn = true →
      Converted r s.family u a x i v → Converted r s.family v b y j n →
      InvokedWith strict r s e m q a b i j n
  | equal {y : V} {l u n : Memory S} {i j : ObjectId} : s.mode = .equal →
      Evaluated strict r s.family e m q.first a (.object i) l →
      TemporalInvalid.MemberLookup r s.site l.state i →
      Evaluated strict r s.family e l q.second b y u → r.calls r.fn = true →
      TemporalInvalid.Enters s.site u.state i [y] → Stored r s.family u a i →
      Converted r s.family u b y j n → InvokedWith strict r s e m q a b i j n

structure Pair (strict : Bool) (r : Realm) (s : Signature) (e : Env)
    (m : Memory S) (q : Query) (a b : Stamp) (i j : ObjectId) (n : Memory S) : Prop where
  call : InvokedWith strict r s e m q a b i j n
  left : Stored r s.family n a i
  right : Stored r s.family n b j
  separate : j ≠ i

theorem invoke (strict : Bool) (live : Home r s m.state)
    (env : Present r s.family writable ds e m)
    (first : q.first.read s.family ds = some a) (second : q.second.read s.family ds = some b)
    (ready : (decide (s.mode = .compare) || q.first.object) = true) :
    ∃ i j n, Pair strict r s e m q a b i j n ∧ Ext m n := by
  obtain ⟨x,l,lhs,left,ml⟩ := evaluate strict live env first
  have after := live.more ml.heap
  obtain ⟨y,u,rhs,right,lu⟩ := evaluate strict after (env.more ml) second
  have mu := ml.next lu
  cases mode : s.mode with
  | compare =>
    obtain ⟨i,v,ca,one,uv⟩ := convert (left.more lu)
    obtain ⟨j,n,cb,two,vn⟩ := convert (right.more uv)
    exact ⟨i,j,n,⟨.compare mode (live.method.resolved strict) lhs rhs live.method.callable ca cb,
      one.slots.more vn,two.slots,two.distinct one.slots⟩,mu.next (uv.next vn)⟩
  | equal =>
    rw [mode] at ready
    obtain ⟨i,rfl,obj⟩ := receiver lhs ready
    have member : s.site.op.proto = true := by rw [Signature.site,mode]; rfl
    have method := obj.ready.method after.method member
    have held := obj.more lu
    obtain ⟨j,n,cb,two,un⟩ := convert right
    exact ⟨i,j,n,⟨.equal mode lhs method rhs live.method.callable
      (TemporalInvalid.enters (s := s.site) held.ready _) held cb,
      held.more un,two.slots,two.distinct held⟩,mu.next un⟩

end JsProof.Test262.TemporalRelations
