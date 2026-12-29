import Test262JSONStringValue

/-! Evaluate all actual arguments before inspecting the replacer or
creating the wrapper. The live heap is passed to the next observation,
including a second stringify call used as a comparison value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringify
open Objects
open Values (Text)
open GeneratorMeta (V)
open JSONStringRealm (State Facts localValue ops)
open JSONStringValue (Term evaluate)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Args where
  value : Term
  replacer : Term := JSONStringValue.undef
  space : Term := JSONStringValue.undef
  deriving Repr, Lean.ToExpr

inductive Want where
  | same (text : Option Text)
  | binding (name : String)
  | other (arg : Args)
  | typeError
  deriving Repr, Lean.ToExpr

abbrev Reply := Outcome Facts (Option Text)

def call (s : State) (a : Args) : Option Reply := do
  let (v,t) ← evaluate s a.value
  let (r,u) ← evaluate t a.replacer
  let (space,h) ← evaluate u a.space
  JSONSetup.run (ops h) 64 0 h v r space

def Called (s : State) (a : Args) (out : Reply) :=
  ∃ v t r u gap h,
    evaluate s a.value = some (v,t) ∧ evaluate t a.replacer = some (r,u) ∧
    evaluate u a.space = some (gap,h) ∧ JSONSetup.Run (ops h) 64 0 h v r gap out

theorem called {s a out} (ok : call s a = some out) : Called s a out := by
  unfold call at ok
  obtain ⟨⟨v,t⟩,value,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨r,u⟩,replacer,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨gap,h⟩,width,ok⟩ := bind_some_iff.mp ok
  exact ⟨_,_,_,_,_,_,value,replacer,width,JSONSetup.run_iff.mp ok⟩

theorem Called.exact {s a out} (ok : Called s a out) : call s a = some out := by
  obtain ⟨v,t,r,u,gap,h,value,replacer,width,trace⟩ := ok
  unfold call
  rw [value]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [replacer]
  dsimp only
  rw [width]
  exact JSONSetup.run_iff.mpr trace

def asValue : Option Text → V
  | none => .undef
  | some text => .primitive (.text text)

def observe (s : State) (a : Args) (want : Want) : Option State := do
  let answer ← call s a
  match answer,want with
  | (.typeError,t),.typeError => return t
  | (.normal v,t),.same text =>
    guard (decide (v = text))
    return t
  | (.normal v,t),.binding name =>
    guard (decide (localValue t name = some (asValue v)))
    return t
  | (.normal v,t),.other b =>
    let (.normal w,u) ← call t b | none
    guard (decide (v = w))
    return u
  | _,_ => none

inductive Observed (s : State) (a : Args) : Want → State → Prop where
  | typeError : Called s a (.typeError,t) → Observed s a .typeError t
  | text : Called s a (.normal text,t) → Observed s a (.same text) t
  | binding : Called s a (.normal v,t) → localValue t name = some (asValue v) →
      Observed s a (.binding name) t
  | other : Called s a (.normal v,t) → Called t b (.normal v,u) → Observed s a (.other b) u

theorem observed {s a want t} (ok : observe s a want = some t) : Observed s a want t := by
  unfold observe at ok
  obtain ⟨⟨result,h⟩,first,ok⟩ := bind_some_iff.mp ok
  cases result with
  | throwValue => cases want <;> cases ok
  | typeError =>
    cases want <;> cases ok
    exact .typeError (called first)
  | normal v =>
    cases want with
    | typeError => cases ok
    | same text =>
      obtain ⟨_,eq,ok⟩ := bind_some_iff.mp ok
      cases ok
      have same : v = text := of_decide_eq_true (acceptedGuard eq)
      subst text
      exact .text (called first)
    | binding name =>
      obtain ⟨_,eq,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .binding (called first) (of_decide_eq_true (acceptedGuard eq))
    | other b =>
      obtain ⟨⟨next,u⟩,second,ok⟩ := bind_some_iff.mp ok
      cases next with
      | typeError | throwValue => cases ok
      | normal w =>
        obtain ⟨_,eq,ok⟩ := bind_some_iff.mp ok
        cases ok
        have same : v = w := of_decide_eq_true (acceptedGuard eq)
        subst w
        exact .other (called first) (called second)

end JsProof.Test262.JSONStringify
