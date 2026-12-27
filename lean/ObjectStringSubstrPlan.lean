import ObjectStringSubstr
import ObjectStringPositionLaws

/-! The receiver, start and length convert in that order. An explicitly
undefined length skips the last conversion. A supplied object returning
undefined is converted and its NaN counts as zero. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Substr
open Values (Text Datum Number)

def finish (args : List Value) (s : Text) (a : Number) : Plan :=
  let endAt (n : Option Offset) := Plan.done (.text (answer s (ArraySearch.truncate a) n))
  match endArg args with
  | none => endAt none
  | some v => .ask (.number v) fun b => endAt (some (ArraySearch.truncate b))

def plan (x : Value) (args : List Value) : Plan :=
  if nullish x then .typeError
  else .ask (.text x) fun s => .ask (.number (firstArg args)) (finish args s)

variable {S : Type} {ops : Ops S} {h final : Heap S} {d : Datum}
  {es : List Event} {x : Value} {args : List Value}

theorem require (ops : Ops S) (h : Heap S) (args : List Value) :
    (plan .undef args).run ops h = some ⟨.typeError,h,[]⟩ ∧
    (plan (.primitive .null) args).run ops h = some ⟨.typeError,h,[]⟩ := ⟨rfl,rfl⟩

theorem implicit (x start : Value) (rest : List Value) :
    plan x (start :: .undef :: rest) = plan x [start] := rfl

inductive Length (ops : Ops S) (h : Heap S) :
    Option Value → Option Offset → Heap S → List Event → Prop where
  | implicit : Length ops h none none h []
  | explicit : toNumber ops h v = some (.normal b,t) →
      Length ops h (some v) (some (ArraySearch.truncate b)) t [.number v (.normal b)]

theorem finish_iff {s : Text} {a : Number} :
    (finish args s a).run ops h = some ⟨.normal d,final,es⟩ ↔
      ∃ n, Length ops h (endArg args) n final es ∧
        d = .text (answer s (ArraySearch.truncate a) n) := by
  constructor
  · intro ok
    cases hit : endArg args with
    | none =>
      rw [finish,hit] at ok
      cases ok
      exact ⟨none,.implicit,rfl⟩
    | some v =>
      rw [finish,hit] at ok
      obtain ⟨b,u,_,third,done,rfl⟩ := normal_ask_iff.mp ok
      cases done
      exact ⟨_,.explicit third,rfl⟩
  · rintro ⟨n,length,rfl⟩
    rw [finish]
    generalize endArg args = endValue at *
    cases length with
    | implicit => rfl
    | explicit step => exact normal_ask_iff.mpr ⟨_,_,[],step,rfl,rfl⟩

theorem normal_iff :
    (plan x args).run ops h = some ⟨.normal d,final,es⟩ ↔
      nullish x = false ∧ ∃ s t a u n rest,
        toText ops h x = some (.normal s,t) ∧
        toNumber ops t (firstArg args) = some (.normal a,u) ∧
        Length ops u (endArg args) n final rest ∧
        d = .text (answer s (ArraySearch.truncate a) n) ∧
        es = .text x (.normal s) :: .number (firstArg args) (.normal a) :: rest := by
  rw [plan]
  split
  next bad =>
    refine ⟨fun ok => (by cases ok),fun yes => ?_⟩
    exact False.elim (Bool.noConfusion (bad.symm.trans yes.1))
  next good =>
    constructor
    · intro ok
      obtain ⟨s,t,_,first,next,rfl⟩ := normal_ask_iff.mp ok
      obtain ⟨a,u,rest,second,done,rfl⟩ := normal_ask_iff.mp next
      obtain ⟨n,last,eq⟩ := finish_iff.mp done
      exact ⟨Bool.eq_false_iff.mpr good,s,t,a,u,n,rest,first,second,last,eq,rfl⟩
    · rintro ⟨_,s,t,a,u,n,rest,first,second,last,eq,rfl⟩
      have done := (finish_iff (args := args) (s := s) (a := a)).mpr ⟨n,last,eq⟩
      exact normal_ask_iff.mpr ⟨s,t,_,first,normal_ask_iff.mpr ⟨a,u,rest,second,done,rfl⟩,rfl⟩

theorem receiver_throw (valid : nullish x = false)
    (fail : toText ops h x = some (.throwValue e,t)) (args : List Value) :
    (plan x args).run ops h = some ⟨.throwValue e,t,[.text x (.throwValue e)]⟩ := by
  rw [plan,valid]
  change (Plan.ask (.text x) _).run _ _ = _
  rw [Plan.run,Request.invoke,fail]
  rfl

theorem start_throw (valid : nullish x = false)
    (read : toText ops h x = some (.normal s,t))
    (fail : toNumber ops t a = some (.throwValue e,u)) (rest : List Value) :
    (plan x (a :: rest)).run ops h =
      some ⟨.throwValue e,u,[.text x (.normal s),.number a (.throwValue e)]⟩ := by
  rw [plan,valid]
  change (Plan.ask (.text x) _).run _ _ = _
  rw [Plan.run,Request.invoke,read]
  dsimp only
  rw [Plan.run,Request.invoke]
  have same : firstArg (a :: rest) = a := rfl
  rw [same,fail]
  rfl
theorem start_type_error (valid : nullish x = false)
    (read : toText ops h x = some (.normal s,t))
    (fail : toNumber ops t a = some (.typeError,u)) (rest : List Value) :
    (plan x (a :: rest)).run ops h =
      some ⟨.typeError,u,[.text x (.normal s),.number a (.typeError)]⟩ := by
  rw [plan,valid]
  change (Plan.ask (.text x) _).run _ _ = _
  rw [Plan.run,Request.invoke,read]
  dsimp only
  rw [Plan.run,Request.invoke]
  have same : firstArg (a :: rest) = a := rfl
  rw [same,fail]
  rfl

theorem length_throw (valid : nullish x = false)
    (read : toText ops h x = some (.normal s,t))
    (start : toNumber ops t (firstArg args) = some (.normal n,u))
    (present : endArg args = some v)
    (fail : toNumber ops u v = some (.throwValue e,z)) :
    (plan x args).run ops h = some ⟨.throwValue e,z,[.text x (.normal s),
      .number (firstArg args) (.normal n),.number v (.throwValue e)]⟩ := by
  rw [plan,valid]
  change (Plan.ask (.text x) _).run _ _ = _
  rw [Plan.run,Request.invoke,read]
  dsimp only
  rw [Plan.run,Request.invoke,start]
  dsimp only
  rw [finish,present]
  dsimp only
  rw [Plan.run,Request.invoke,fail]
  rfl

theorem length_type_error (valid : nullish x = false)
    (read : toText ops h x = some (.normal s,t))
    (start : toNumber ops t (firstArg args) = some (.normal n,u))
    (present : endArg args = some v)
    (fail : toNumber ops u v = some (.typeError,z)) :
    (plan x args).run ops h = some ⟨.typeError,z,[.text x (.normal s),
      .number (firstArg args) (.normal n),.number v (.typeError)]⟩ := by
  rw [plan,valid]
  change (Plan.ask (.text x) _).run _ _ = _
  rw [Plan.run,Request.invoke,read]
  dsimp only
  rw [Plan.run,Request.invoke,start]
  dsimp only
  rw [finish,present]
  dsimp only
  rw [Plan.run,Request.invoke,fail]
  rfl

end JsProof.Objects.Strings.Substr
