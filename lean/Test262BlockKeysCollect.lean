import Test262BlockKeysArray

/-!
In a plain collection the per-iteration lexical binding is read immediately. Every emitted key goes through push and every stored index, including the final length, is read back from the real array heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockKeys
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open Objects
open Objects.ForIn (Walk still start Visible)
open ForOf.Lexical (Memory Closure Answer collect)
open EditScripts (Realm ops)

def initial : Memory := {outside := .tdz}

def lookup (m : Memory) (k : Text) :=
  ForOf.Lexical.load (m.bind false (text k)) (m.fresh [] false)

theorem lookup_eq (m : Memory) (k : Text) :
    lookup m k = some (.normal (text k)) :=
  ForOf.Lexical.sees_own m [] false (text k) [] m.outside

def gather (array : ObjectId) : List Text → Nat → Memory → Realm → Option Realm
  | [],_,_,h => some h
  | k::ks,n,m,h => do
    let .normal v ← lookup m k | none
    let t ← push h array n v
    gather array ks (n+1) (m.bind false (text k)) t

inductive Appended (a : ObjectId) : List Text → Nat → Memory → Realm → Realm → Prop where
  | nil : Appended a [] n m h h
  | cons (binding : lookup m k = some (.normal (text k)))
      (call : Pushed h a n (text k) t u)
      (rest : Appended a ks (n+1) (m.bind false (text k)) u v) :
    Appended a (k::ks) n m h v

theorem gather_iff {a ks n m h v} :
    gather a ks n m h = some v ↔ Appended a ks n m h v := by
  induction ks generalizing n m h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons k ks ih =>
    constructor
    · intro ok
      obtain ⟨answer,bound,ok⟩ := unpack ok
      rw [lookup_eq] at bound
      cases bound
      obtain ⟨u,called,ok⟩ := unpack ok
      obtain ⟨t,w⟩ := push_iff.mp called
      exact .cons (lookup_eq m k) w (ih.mp ok)
    · intro ok
      cases ok with
      | cons binding call rest =>
        exact repack binding (repack (push_iff.mpr ⟨_,call⟩) (ih.mpr rest))

def observe (h : Realm) (array : ObjectId) : Nat → List Text → Bool
  | _,[] => true
  | n,k::ks => decide (read h array (Assign.indexKey n) = some (text k)) &&
      observe h array (n+1) ks

inductive Stored (h : Realm) (a : ObjectId) : Nat → List Text → Prop where
  | nil : Stored h a n []
  | cons (head : read h a (Assign.indexKey n) = some (text k)) (rest : Stored h a (n+1) ks) :
    Stored h a n (k::ks)

theorem stored_iff {h a n ks} : observe h a n ks = true ↔ Stored h a n ks := by
  induction ks generalizing n with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons k ks ih =>
    rw [observe,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun ⟨head,rest⟩ => .cons head rest,fun w => by cases w; exact ⟨by assumption,by assumption⟩⟩

def returned (x : Input) (h : Realm) : Option (ObjectId × Realm) := do
  let ks ← names x
  let (a,t) := empty h
  let u ← gather a ks 0 initial t
  guard (read u a Assign.lengthKey = some (num ks.length))
  guard (observe u a 0 ks)
  pure (a,u)

structure Returned (x : Input) (h : Realm) (a : ObjectId) (u : Realm) (ks : List Text) : Prop where
  order : Enumerated x ks
  identity : a = (empty h).1
  writes : Appended a ks 0 initial (empty h).2 u
  length : read u a Assign.lengthKey = some (num ks.length)
  contents : Stored u a 0 ks

theorem returned_iff {x h a u} : returned x h = some (a,u) ↔ ∃ ks, Returned x h a u ks := by
  constructor
  · intro ok
    obtain ⟨ks,keys,ok⟩ := unpack ok
    obtain ⟨_,got,ok⟩ := unpack ok
    obtain ⟨_,len,ok⟩ := unpack ok
    obtain ⟨_,all,ok⟩ := unpack ok
    cases ok
    exact ⟨ks,names_iff.mp keys,rfl,gather_iff.mp got,allowed len,stored_iff.mp (allowed all)⟩
  · rintro ⟨ks,w⟩
    obtain ⟨ks,rfl,writes,len,items⟩ := w
    exact repack (names_iff.mpr ks) (repack (gather_iff.mpr writes) (repack (permit len)
      (repack (permit (stored_iff.mpr items)) rfl)))

theorem Returned.exact {x h a u ks} (w : Returned x h a u ks) :
    h.node a = none ∧ Stored u a 0 ks ∧ ks.Nodup ∧
    ∀ k, k ∈ ks ↔ Visible x.heap (some 0) k :=
  ⟨by rw [w.identity];exact (allocated h).1,w.contents,w.order.exact⟩

end JsProof.Test262.BlockKeys
