import FlowTemporalChainScope

/-!
Each update uses the result of its predecessor as the receiver and
omits the options argument. The immutable original is still the source
of the expected era fields. Observe it only after writing the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalWith (receiver receiver_iff gate gate_iff change_iff publish_iff)
open TemporalDay (Extension)
open TemporalBoundaryComposition (observe observe_iff)

def change (r : TemporalMerge.Realm) (p : Params) (x : Assertion)
    (id : ObjectId) (v : DateValue) (j : ObjectId) (z : DateValue) : Plan S :=
  capture fun w a =>
    after (receiver r p v id (choose fun i =>
      seq (prepare r.base (TemporalMerge.property x.edit.input) i)
        (gate p id [.object i] (TemporalWith.change p v x.edit.input z
          (TemporalWith.publish r p id z j skip)))))
      (fun t b => Extension w a t b)

theorem changed_iff :
    Pass (change r p x id v j z) w a t b ↔
      TemporalChain.Applied r p x id v w a j z t ∧ b = put a j p.system := by
  rw [change,capture_iff,after_iff,receiver_iff,choose_iff]
  constructor
  · rintro ⟨⟨slot,lookup,i,run⟩,kept⟩
    obtain ⟨u,l,make,call⟩ := seq_iff.mp run
    obtain ⟨bag,rfl⟩ := prepare_iff.mp make
    rw [gate_iff,change_iff,publish_iff] at call
    obtain ⟨enter,changed,m,invoke,new,diff,atJ,last⟩ := call
    obtain ⟨rfl,rfl⟩ := skip_iff.mp last
    exact ⟨⟨slot,lookup,⟨i,u,bag,enter,invoke,new⟩,changed,diff,atJ,kept⟩,rfl⟩
  · rintro ⟨⟨slot,lookup,⟨i,u,bag,enter,invoke,new⟩,changed,diff,atJ,kept⟩,rfl⟩
    exact ⟨⟨slot,lookup,i,seq_iff.mpr ⟨u,a,prepare_iff.mpr ⟨bag,rfl⟩,gate_iff.mpr
      ⟨enter,change_iff.mpr ⟨changed,publish_iff.mpr
        ⟨t,invoke,new,diff,atJ,skip_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩⟩,kept⟩

def step (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (original : DateValue)
    (src : ObjectId) (x : Assertion) (id : ObjectId) (v : DateValue) (e : Env)
    (j : ObjectId) (z : DateValue) (f : Env) : Plan S :=
  seq (change r p x id v j z) <|
    before (fun _ _ => Write strict e (key x.edit.name) (.object j) f) <|
    before (fun t b => At r p original t b src) <|
    before (fun _ _ => decode p.system p.kind original.place.year (original.payload p.kind) =
        some (original.read p.system p.kind)) <|
      observe p (x.expected (original.read p.system p.kind)) z

theorem step_iff :
    Pass (step strict r p original src x id v e j z f) w a t b ↔
    TemporalChain.Applied r p x id v w a j z t ∧
      TemporalChain.Write strict e (key x.edit.name) (.object j) f ∧
      At r p original t b src ∧
      decode p.system p.kind original.place.year (original.payload p.kind) =
        some (original.read p.system p.kind) ∧
      TemporalMerge.Observed (x.expected (original.read p.system p.kind)) p z ∧
      b = put a j p.system := by
  rw [step,seq_iff]
  constructor
  · rintro ⟨u,l,act,last⟩
    obtain ⟨call,eq⟩ := changed_iff.mp act
    rw [before_iff,write_iff,before_iff,before_iff,observe_iff] at last
    obtain ⟨store,held,read,checked,rfl,rfl⟩ := last
    exact ⟨call,store,held,read,checked,eq⟩
  · rintro ⟨call,store,held,read,checked,eq⟩
    exact ⟨_,_,changed_iff.mpr ⟨call,eq⟩,before_iff.mpr ⟨write_iff.mpr store,
      before_iff.mpr ⟨held,before_iff.mpr ⟨read,observe_iff.mpr ⟨checked,rfl,rfl⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalChainComposition
