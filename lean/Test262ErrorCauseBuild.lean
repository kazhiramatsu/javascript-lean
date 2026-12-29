import Test262ErrorCauseWorld

/-!
The error is allocated first, then the optional message converted and installed, then cause inspected, then the pristine AggregateError input copied to a new empty array. The actual fresh receiver is updated at each stage. Earlier heap entries survive even when several calls share an input array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorFamily (Family)
open ErrorIdentity (place Live Ready seed Target Kind)
open ErrorRender (noGetters)

def errorsKey := varKey "errors"
def emptyInput := ErrorIdentity.emptyList .here
def sourceArray := seed.nodes.length

def Supplied (h : Store) (kind : ErrorIdentity.Kind) : Prop :=
  match kind with
  | .aggregate => h.node sourceArray = some emptyInput
  | .basic _ => True
  | .suppressed => False

theorem supplied_next {h t : Store} (input : Supplied h k) (ext : Extension h t) :
    Supplied t k := by
  cases k with
  | basic => trivial
  | suppressed => exact input
  | aggregate => exact ext.keeps _ _ input

def Finish (h : Store) (kind : ErrorIdentity.Kind) (i : ObjectId) (o : Object) (t : Store) (result : Object) :=
  match kind with
  | .aggregate =>
    let u := (place h false emptyInput).2
    h.node sourceArray = some emptyInput ∧ sourceArray ≠ h.nodes.length ∧
    Defined i errorsKey (.object h.nodes.length) u (.normal (),t) ∧
    t.node h.nodes.length = some emptyInput ∧
    result = o.put errorsKey (hidden (.object h.nodes.length))
  | .basic _ => t = h ∧ result = o
  | .suppressed => False

def Stable (o result : Object) : Prop :=
  result.own messageKey = o.own messageKey ∧ result.own causeKey = o.own causeKey

theorem finish {h prior : Store} (ext : Extension prior h) (ok : Ready h)
    (old : Ready prior) (input : Supplied h k) (node : h.node prior.nodes.length = some o)
    (open_ : o.extensible = true) (clear : o.own errorsKey = none) :
    ∃ t obj, Finish h k prior.nodes.length o t obj ∧ Stable o obj ∧
      t.node prior.nodes.length = some obj ∧ Ready t ∧ Extension prior t := by
  cases k with
  | basic => exact ⟨h,o,⟨rfl,rfl⟩,⟨rfl,rfl⟩,node,ok,ext⟩
  | suppressed => cases input
  | aggregate =>
    let u := (place h false emptyInput).2
    let built := o.put errorsKey (hidden (.object h.nodes.length))
    have kept : u.node prior.nodes.length = some o :=
      ErrorIdentity.place_preserves false emptyInput node
    have fresh : u.node h.nodes.length = some emptyInput := ErrorIdentity.place_node _ _ _
    have same := changed u prior.nodes.length built
    have result := Heap.node_setNode kept built
    have unique : h.nodes.length ≠ prior.nodes.length := (Nat.ne_of_lt (Heap.node_lt node)).symm
    refine ⟨_,built,⟨input,Nat.ne_of_lt (Heap.node_lt input),⟨o,kept,open_,clear,rfl⟩,
      (same.2.2 _ unique).trans fresh,rfl⟩,⟨?_,?_⟩,result,
      after_edit (ok.placed false emptyInput) old.length same,
      (ext.trans (.add _ false emptyInput)).edit same⟩
    · exact Object.own_put_other _ (by decide : messageKey ≠ errorsKey) _
    · exact Object.own_put_other _ (by decide : causeKey ≠ errorsKey) _

def messageValue : Option Text → V
  | none => .undef
  | some s => text s

def Permitted (m : Option Text) : Prop := ∀ s, m = some s → Strings.allowed s = true

def addMessage (h : Store) (i p : ObjectId) : Option Text → Store
  | none => h
  | some s => h.setNode i (messageObject p s)

theorem message {h : Store} (m : Option Text) (ok : Permitted m)
    (node : h.node i = some (ErrorRender.make p none)) :
    let t := addMessage h i p m
    ErrorAbrupt.initMessage (ErrorRender.ops noGetters) h i (messageValue m) = some (.normal (),t) ∧
    Changed h t i ∧ t.node i = some (ErrorRender.make p m) := by
  cases m with
  | none => exact ⟨rfl,.refl _ _,node⟩
  | some s =>
    have string : Strings.toText (ErrorRender.ops noGetters) h (text s) = some (.normal s,h) := by
      change (if Strings.allowed s then some (Objects.Completion.normal s) else none).map
        (fun x => (x,h)) = _
      rw [ok s rfl];rfl
    refine ⟨?_,changed _ _ _,Heap.node_setNode node (messageObject p s)⟩
    have given : text s ≠ .undef := by intro e;cases e
    rw [ErrorAbrupt.initMessage,messageValue,ite_eq_right given,string]
    dsimp only [Option.bind_eq_bind,Option.bind,Outcome.bind]
    rw [node];rfl

theorem fields (m : Option Text) (p : ObjectId) (q : Choice) :
    let first := ErrorRender.make p m
    let obj := q.result first
    first.extensible = true ∧ first.own causeKey = none ∧
    obj.extensible = true ∧ obj.own errorsKey = none ∧
    obj.own messageKey = m.map (fun s => hidden (text s)) ∧
    obj.own causeKey = q.value.map hidden := by
  cases m <;> cases q <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Built (h : Store) (k : ErrorIdentity.Kind) (m : Option Text) (q : Choice)
    (t : Store) (i : ObjectId) (obj : Object) :=
  let a := (q.prepare h).2
  let p := Target.here.proto k
  let u := (place a true (ErrorRender.make p none)).2
  i = a.nodes.length ∧ Supplied h k ∧
  Get noGetters a (Target.here.ctor k) ErrorIdentity.prototypeKey (.object (Target.here.ctor k)) 1
    (.normal (.object p),a) ∧
  a.node i = none ∧ u.node i = some (ErrorRender.make p none) ∧
  ErrorIdentity.isError u (.object i) = true ∧
  ∃ b c, ErrorAbrupt.initMessage (ErrorRender.ops noGetters) u i (messageValue m) = some (.normal (),b) ∧
    Installed (ordinary noGetters) b i (q.prepare h).1 (.normal (),c) ∧
    Finish c k i (q.result (ErrorRender.make p m)) t obj

structure Made (h : Store) (k : ErrorIdentity.Kind) (m : Option Text) (q : Choice)
    (t : Store) (i : ObjectId) (obj : Object) : Prop where
  run : Built h k m q t i obj
  extension : Extension h t
  valid : Ready t
  fresh : h.nodes.length ≤ i
  node : t.node i = some obj
  message : obj.own messageKey = m.map (fun s => hidden (text s))
  cause : obj.own causeKey = q.value.map hidden

theorem make {h : Store} (ok : Ready h) (input : Supplied h k)
    (allowed : Permitted m) (q : Choice) :
    ∃ t i obj, Made h k m q t i obj := by
  let a := (q.prepare h).2
  let i := a.nodes.length
  let p := Target.here.proto k
  let blank := ErrorRender.make p none
  let u := (place a true blank).2
  let b := addMessage u i p m
  let o := ErrorRender.make p m
  let c := q.apply b i o
  obtain ⟨arg,prior,first⟩ := q.prepared ok
  have fresh : u.node i = some blank := ErrorIdentity.place_node _ true _
  obtain ⟨msg,b1,read⟩ := message m allowed fresh
  have ab : Extension a b := (Extension.add a true blank).edit b1
  have vb : Ready b := after_edit (first.placed true blank) first.length b1
  obtain ⟨op,clear,ext,empty,main,key⟩ := fields m p q
  obtain ⟨installed,b2,hit⟩ := (arg.keep ab).applied vb read op clear noGetters
  have ac : Extension a c := ab.edit b2
  have vc : Ready c := after_edit vb first.length b2
  have arr := supplied_next input (prior.trans ac)
  obtain ⟨t,obj,copy,same,node,last,kept⟩ := finish ac vc first arr hit ext empty
  exact ⟨t,i,obj,⟨⟨rfl,input,first.proto .here k noGetters,a.allocate_fresh blank,fresh,
    first.live.fresh true blank,b,c,msg,installed,copy⟩,prior.trans kept,last,prior.size,
    node,same.1.trans main,same.2.trans key⟩⟩

end JsProof.Test262.ErrorCause
