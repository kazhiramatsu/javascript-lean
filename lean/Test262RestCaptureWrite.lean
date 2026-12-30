import Test262RestCaptureReadList
import ObjectArgumentsMap

/-!
Write both indexed properties through ordinary Set. The visible arguments object projects length and numbered data properties. Its omitted callee and iterator descriptors are never read or written by this grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestCapture
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)
open RestArguments (deny root global initial packed object cell Captured capture numbers number message same)
open Arguments.Apply (Items Listed)

variable {h : Realm} {o : Object} {j i : ObjectId} {k : Key} {old : V}

def changed (s : Realm) (obj : Object) (idx : ObjectId) (prop : Key) (v : V) :=
  s.setNode idx (obj.put prop (.fresh v))

theorem written (hit : h.node i = some o) (own : o.own k = some (.fresh old))
    (v : V) :
    let t := changed h o i k v
    Set deny h i k v (.object i) 1 (.normal true,t) ∧
    t.node i = some (o.put k (.fresh v)) ∧
    Get deny t i k (.object i) 1 (.normal v,t) ∧
    (∀ r, r ≠ i → t.node r = h.node r) := by
  have live := Heap.node_setNode hit (o.put k (.fresh v))
  exact ⟨⟨_,.own hit own,.data (.replace hit own)⟩, live,
    ⟨_,.own live (Object.own_put ..),.data⟩,
    fun _ ne => h.node_setNode_other ne _⟩

def linked (strict simple : Bool) := !strict && simple

/-- A non-simple list has no live aliases even in sloppy mode. -/
theorem disabled (strict : Bool) (v : V) (d : Option Descriptor) :
    (Arguments.Binding.mk v (linked strict false)).sync d = ⟨v,false⟩ := by
  cases strict <;> exact Arguments.sync_disabled v d

theorem simple_link (v w : V) :
    (Arguments.Binding.mk v (linked false true)).sync (some (.fresh w)) = ⟨w,true⟩ := rfl

def update0 (o : Object) (v : V) := o.put (indexKey 0) (.fresh v)
def update1 (o : Object) (v : V) := o.put (indexKey 1) (.fresh v)

def Mutated (strict : Bool) (s : Realm) (id rest : ObjectId)
    (a b : V) (xs : List V) (first second : V) :=
  let args := Arguments.visible 0 (a::b::xs)
  let mid := s.setNode id (update0 args first)
  let last := mid.setNode id (update1 (update0 args first) second)
  Set deny s id (indexKey 0) first (.object id) 1 (.normal true,mid) ∧
  Get deny mid id (indexKey 0) (.object id) 1 (.normal first,mid) ∧
  (Arguments.Binding.mk a (linked strict false)).sync
    ((update0 args first).own (indexKey 0)) = ⟨a,false⟩ ∧
  Set deny mid id (indexKey 1) second (.object id) 1 (.normal true,last) ∧
  Get deny last id (indexKey 1) (.object id) 1 (.normal second,last) ∧
  Get deny last id (indexKey 0) (.object id) 1 (.normal first,last) ∧
  (Arguments.Binding.mk (.object rest) (linked strict false)).sync
    ((update1 (update0 args first) second).own (indexKey 1)) = ⟨.object rest,false⟩ ∧
  last.node rest = some (object (b::xs)) ∧ Compared last rest (b::xs) (b::xs)

theorem mutated {a b : V} {xs : List V} (strict : Bool)
    (args : h.node i = some (Arguments.visible 0 (a::b::xs)))
    (arr : h.node j = some (object (b::xs))) (ne : j ≠ i)
    (small : (a::b::xs).length ≤ Arrays.maxLength) (first second : V) :
    Mutated strict h i j a b xs first second := by
  let src := Arguments.visible 0 (a::b::xs)
  let o1 := update0 src first
  let o2 := update1 o1 second
  let h1 := h.setNode i o1
  let h2 := h1.setNode i o2
  have initial0 : src.own (indexKey 0) = some (.fresh a) :=
    Arguments.initial_index _ _ _ small (by decide)
  have initial1 : src.own (indexKey 1) = some (.fresh b) :=
    Arguments.initial_index _ _ _ small (by decide)
  have own1 : o1.own (indexKey 1) = some (.fresh b) :=
    (Object.own_put_other src (show indexKey 1 ≠ indexKey 0 by decide) _).trans initial1
  have final0 : o2.own (indexKey 0) = some (.fresh first) :=
    (Object.own_put_other o1 (show indexKey 0 ≠ indexKey 1 by decide) _).trans
      (Object.own_put ..)
  obtain ⟨s1,n1,v1,keep1⟩ := written args initial0 first
  obtain ⟨s2,n2,v2,keep2⟩ := written n1 own1 second
  have stable : h2.node j = some (object (b::xs)) :=
    (keep2 j ne).trans ((keep1 j ne).trans arr)
  have room : (b::xs).length ≤ Arrays.maxLength := Nat.le_trans (Nat.le_succ _) small
  exact ⟨s1,v1,disabled ..,s2,v2,⟨_,.own n2 final0,.data⟩,disabled ..,
    stable, compared stable room rfl⟩

end JsProof.Test262.RestCapture
