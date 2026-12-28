import Test262LiteralKeysCall

/-!
The key is evaluated first. An abrupt result bypasses definition of the method. Integers are admitted only when each updated counter is bounded by the exact nonnegative int32 interval. Value evaluation uses the post-key heap, including the effects of the primitive conversion hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)
open Objects (Outcome)

def bump (h : Store) (isKey : Bool) : Option (Nat × Store) := do
  let next := h.extra.counter + 1
  guard (next ≤ Classes.WithComputed.limit)
  let t := {h with extra := {h.extra with counter := next}}
  pure (next,log t (.increment isKey next))

theorem incremented {h isKey n t} (ok : bump h isKey = some (n,t)) :
    n = h.extra.counter+1 ∧ t.extra.counter = n ∧ n ≤ Classes.WithComputed.limit ∧
      t.extra.trace = h.extra.trace ++ [.increment isKey n] := by
  obtain ⟨_,guarded,ok⟩ := unpack ok
  cases ok
  by_cases inRange : h.extra.counter+1 ≤ Classes.WithComputed.limit
  · exact ⟨rfl,rfl,inRange,rfl⟩
  · rw [guard,ite_eq_right inRange] at guarded; cases guarded

def nameOf (v : Prim) : Option Text := do
  let .string s ← keyOf v | none
  pure s

def failure (h : Store) : ObjectId × Store :=
  let (_,u) := h.allocate (fn GeneratorMeta.functionProto "" 0)
  let (e,t) := u.allocate {prototype := some testErrorProto}
  let after := {t with extra := {t.extra with errors := e::t.extra.errors}}
  (e,log after (.throwKey e))

def evaluate (h : Store) : Source → Option (Outcome State Text)
  | .primitive p => do pure (.normal (← nameOf p),h)
  | .identifier => do
    let s := h.extra.outer
    pure (.normal (← nameOf (.text s)),log h (.readName s))
  | .member obj s => do
    let hit ← Objects.search h obj (.string s) h.nodes.length
    pure (.normal (← nameOf (.flag hit.isSome)),h)
  | .object id => do
    let (s,t) ← coerce h id
    pure (.normal (← nameOf (.text s)),t)
  | .increment => do
    let (n,t) ← bump h true
    pure (.normal (← nameOf (.natural n)),t)
  | .raise =>
    let (e,t) := failure h
    some (.throwValue (.object e),t)

def data (h : Store) (dest : ObjectId) (name : Text) (v : V) : Option Store := do
  let t ← LiteralMethod.data h dest (.string name) v
  pure (log t (.data name v))

def define (strict : Bool) (h : Store) (dest : ObjectId) (name : Text) :
    Entry → Option Store
  | .method gen => install h dest name (LiteralMethod.kind gen) strict .empty
  | .getter out => install h dest name .getter strict (.getter out)
  | .setter => install h dest name .setter strict .setter
  | .value v => data h dest name v
  | .shared => data h dest name h.extra.shared
  | .increment => do
    let (n,t) ← bump h false
    data t dest name (num n)

def property (strict : Bool) (h : Store) (dest : ObjectId) (input : Source) (body : Entry) :
    Option (Outcome State Unit) := do
  let r ← evaluate h input
  Objects.Outcome.bind r fun name t => do pure (.normal (),← define strict t dest name body)

theorem property_iff {strict h dest input body t} :
    property strict h dest input body = some (.normal (),t) ↔
      ∃ name u, evaluate h input = some (.normal name,u) ∧ define strict u dest name body = some t := by
  constructor
  · intro ok
    obtain ⟨⟨r,u⟩,keyRun,next⟩ := unpack ok
    cases r with
    | normal s =>
      obtain ⟨_,written,done⟩ := unpack next
      cases done
      exact ⟨s,u,keyRun,written⟩
    | _ => cases next
  · rintro ⟨name,u,ran,done⟩
    exact repack ran (repack done rfl)

theorem supplied {strict h dest id t}
    (ok : property strict h dest (.object id) .shared = some (.normal (),t)) :
    ∃ s u name v, Objects.Conversion.Exotic.FromObject ops 1 h id (some .string)
        (.normal (text s),u) ∧ nameOf (.text s) = some name ∧
      LiteralMethod.Defined u dest (.string name) (.full (.fresh u.extra.shared)) v ∧
      t = log v (.data name u.extra.shared) := by
  obtain ⟨name,u,evaluated,done⟩ := property_iff.mp ok
  obtain ⟨⟨s,v⟩,converted,rest⟩ := unpack evaluated
  obtain ⟨_,named,rest⟩ := unpack rest
  cases rest
  obtain ⟨w,made,rest⟩ := unpack done
  cases rest
  exact ⟨s,u,name,w,(coerce_sound converted).1,named,LiteralMethod.put_iff.mp made,rfl⟩

theorem raised (h : Store) (strict : Bool) (dest : ObjectId) (entry : Entry) :
    let (id,t) := failure h
    property strict h dest .raise entry = some (.throwValue (.object id),t) ∧
    t.extra.methods = h.extra.methods ∧ t.extra.visible = h.extra.visible ∧
    t.extra.errors = id::h.extra.errors ∧ h.node id = none ∧
      t.node id = some {prototype := some testErrorProto} := by
  let u := h.allocate (fn GeneratorMeta.functionProto "" 0)
  let err : Object := {prototype := some testErrorProto}
  have fr := u.2.allocate_fresh err
  refine ⟨rfl,rfl,rfl,rfl,?_,u.2.node_allocate _⟩
  change h.node (u.2.allocate err).1 = none
  cases prior : h.node (u.2.allocate err).1 with
  | none => rfl
  | some obj =>
    have old : u.2.node (u.2.allocate err).1 = some obj := Heap.allocate_preserves prior _
    rw [fr] at old
    cases old

theorem counter_order {strict h dest t}
    (ok : property strict h dest .increment .increment = some (.normal (),t)) :
    ∃ name, nameOf (.natural (h.extra.counter + 1)) = some name ∧
      t.extra.counter = h.extra.counter + 2 ∧
      t.extra.trace = h.extra.trace ++ [.increment true (h.extra.counter+1),
        .increment false (h.extra.counter+2),.data name (num (h.extra.counter+2))] := by
  obtain ⟨name,u,evaluated,done⟩ := property_iff.mp ok
  obtain ⟨⟨n,v⟩,first,rest⟩ := unpack evaluated
  obtain ⟨_,named,rest⟩ := unpack rest
  cases rest
  obtain ⟨⟨m,w⟩,second,run⟩ := unpack done
  obtain ⟨x,defined,rest⟩ := unpack run
  cases rest
  obtain ⟨rfl,c1,_,t1⟩ := incremented first
  obtain ⟨rfl,c2,_,t2⟩ := incremented second
  obtain ⟨_,_,_,_,_,frame⟩ := (LiteralMethod.put_iff.mp defined).applied
  refine ⟨name,named,?_,?_⟩
  · change x.extra.counter = _
    rw [frame,c2,c1]
  · change x.extra.trace ++ _ = _
    rw [frame,t2,t1,c1,List.append_assoc,List.append_assoc]
    rfl

end JsProof.Test262.LiteralKeys
