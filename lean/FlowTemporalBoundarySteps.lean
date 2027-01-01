import FlowTemporalBoundaryGetter

/-!
The do-while body updates the cursor binding before testing the day.
The observed guard value therefore comes from the new receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

variable {v₀ : V} {name : Key}

def Assigns (strict : Bool) (e : Env) (k : Key) (v : V) (f : Env) : Prop :=
  Flow.Counter.Trace (Flow.Counter.edit fun u => u.assign (.script strict) k v) e () f ∧
  Flow.Counter.Trace (Flow.Counter.see strict k v) f () f ∧ f.locals = e.locals ∧
  ∀ q, q ≠ k → f.target.own q = e.target.own q

theorem assigns_iff : Assigns strict e name v₀ f ↔ TemporalChain.Write strict e name v₀ f := by
  rw [Assigns,Flow.Counter.edit_iff,Flow.Counter.see_iff,and_iff_left rfl]
  exact ⟨fun ⟨edit,read,kept,other⟩ => ⟨edit,read,kept,other⟩,
    fun h => ⟨h.assign,h.read,h.locals,h.other⟩⟩

structure Point where
  id : ObjectId
  date : DateValue
  env : Env

variable {x y : Point}

def step (strict : Bool) (r : Host) (p : Params) (sub back : Bool) (x y : Point) : Plan S :=
  seq (invoke r p sub x.id x.date (.literal sub true) y.id y.date) <|
    before (fun _ _ => Assigns strict x.env (cursor back) (.object y.id) y.env)
      (day r p y.id y.date)

theorem step_iff : Pass (step strict r p sub back x y) w a t b ↔
    TemporalBoundary.Invoke r p sub x.id x.date (.literal sub true) w a y.id y.date t b ∧
    TemporalChain.Write strict x.env (cursor back) (.object y.id) y.env ∧
    TemporalBoundary.ReadDay r p y.id y.date t := by
  rw [step,seq_iff]
  constructor
  · rintro ⟨m,l,first,rest⟩
    obtain ⟨assigned,last⟩ := before_iff.mp rest
    obtain ⟨read,rfl,rfl⟩ := day_iff.mp last
    exact ⟨invoke_iff.mp first,assigns_iff.mp assigned,read⟩
  · rintro ⟨op,set,read⟩
    exact ⟨_,_,invoke_iff.mpr op,before_iff.mpr
      ⟨assigns_iff.mpr set,day_iff.mpr ⟨read,rfl,rfl⟩⟩⟩

def go (strict : Bool) (r : Host) (p : Params) (sub back : Bool) (x y : Point) : Plan S :=
  after (step strict r p sub back x y) fun _ _ => y.date.place.day ≠ 1

def stop (strict : Bool) (r : Host) (p : Params) (sub back : Bool) (x y : Point) : Plan S :=
  after (step strict r p sub back x y) fun _ _ => y.date.place.day = 1

theorem branch :
    Pass (step strict r p sub back x y) w a t b ↔
      Pass (go strict r p sub back x y) w a t b ∨ Pass (stop strict r p sub back x y) w a t b := by
  rw [go,stop,after_iff,after_iff]
  constructor
  · intro ran
    by_cases first : y.date.place.day = 1
    · exact Or.inr ⟨ran,first⟩
    · exact Or.inl ⟨ran,first⟩
  · rintro (h|h) <;> exact h.1

theorem exclusive (more : Pass (go strict r p sub back x y) w a t b)
    (last : Pass (stop strict r p sub back x y) w a u l) : False :=
  (after_iff.mp more).2 (after_iff.mp last).2

end JsProof.Test262.TemporalBoundaryComposition
