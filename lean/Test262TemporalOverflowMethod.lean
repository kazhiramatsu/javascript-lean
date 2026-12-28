import Test262TemporalOverflowLoop

/-!
The receiver and optional duration declarations are evaluated even if
the operation uses a new object literal. Reject missing bindings. A
successful method trace establishes which operand each iteration uses.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

variable {S : Type} {r : Realm} {w u v t : World S} {i j : ObjectId} {s : Site} {x : Text}

variable {b : Fixture} {d : Option Input} {op : TemporalInvalid.Op}
  {a : Argument} {xs : List Text}

inductive Refer (j : ObjectId) : Option Input → Argument → Operand → Prop where
  | bound {input} : Refer j (some input) .duration (.fixed (.temporal input) (.object j))
  | literal {fields d : _} : Refer j d (.literal fields) (.fresh fields)

theorem present (ok : d.all validDuration = true) :
    TemporalDefault.present (d.map Amount.instanceOf) = true := by
  cases d with
  | none => rfl
  | some input =>
    change validDuration input = true at ok
    change input.evaluate.isSome = true
    cases eq : input.evaluate with
    | none => rw [validDuration,eq] at ok; cases ok
    | some _ => rfl

theorem refer (env : Env r s w) (proto : s.op.proto = true)
    (receiver : Ready r w s.family i) (slot : Slot r w j (d.map Amount.instanceOf))
    (ok : callOK s d a = true) :
    ∃ arg, Refer j d a arg ∧ Context r s w i arg := by
  have method : s.op ≠ .fromString := by
    intro eq
    rw [eq] at proto
    cases proto
  cases a with
  | duration =>
    cases d with
    | none => cases ok
    | some input =>
      refine ⟨_,.bound,env,fun _ => receiver,Held.construct slot,?_⟩
      rw [suitable.eq_def,ite_eq_right method]
      exact ok
  | literal fields =>
    refine ⟨_,.literal,env,fun _ => receiver,trivial,?_⟩
    rw [suitable.eq_def,ite_eq_right method]
    exact ok

def Method (strict : Bool) (r : Realm) (w : World S) (b : Fixture) (d : Option Input)
    (op : TemporalInvalid.Op) (a : Argument) (xs : List Text) (t : World S) :=
  ∃ i j u v z k arg, Allocated r w (some (.instanceOf b.input)) i u ∧
    Allocated r u (d.map Amount.instanceOf) j v ∧
    TemporalOffset.ArrayLiteral r v xs k z ∧ Refer j d a arg ∧
    Loop strict r ⟨b.input.family,op⟩ i arg k xs z t

theorem method (strict : Bool) (env : Env r ⟨b.input.family,op⟩ w)
    (ok : (Target.method b d op a).valid = true)
    (small : xs.length ≤ Arrays.maxLength) (bad : xs.all rejected = true) :
    ∃ t, Method strict r w b d op a xs t ∧ w.extendsHeap t := by
  simp only [Target.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨proto,first⟩,second⟩,valid⟩ := ok
  obtain ⟨i,u,init,slot,wu⟩ := TemporalDefault.allocate r w (m := some (.instanceOf b.input)) first
  obtain ⟨j,v,next,other,uv⟩ := TemporalDefault.allocate r u (present second)
  obtain ⟨k,z,array,available,vz⟩ := TemporalOffset.literal r v small
  have uz := World.append uv vz
  have wz := World.append wu uz
  obtain ⟨_,_,_,ready⟩ := slot
  obtain ⟨arg,choice,ctx⟩ := refer (env.later wz) proto (ready.preserved uz) (other.later vz) valid
  obtain ⟨_,body,zt⟩ := loop strict ctx available bad
  exact ⟨_,⟨i,j,u,v,z,k,arg,init,next,array,choice,body⟩,World.append wz zt⟩

end JsProof.Test262.TemporalOverflow
