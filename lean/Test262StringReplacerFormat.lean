import Test262StringReplacer

/-!
The first failed object comparison in a replacement hook can throw
during assertion formatting. A primitive string from the actual
argument's toString escapes before the helper formats the expected
value. This is a separate observation from any passing Script.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringReplacer
open Objects
open StringScripts (World)
open Values (Text)

def localFrame (h : World) (x : Context) :=
  (h.allocate (StringHook.object x.request.actuals)).2

def diagnose (p : Program) : Option (Text × Nat × Nat) := do
  let x ← prepare p.setup
  let h ← preflight x p.body
  let actual ← mismatch x p.body x.request.pattern x.request.actuals
  let (why,t) ← abruptFormat x (localFrame h x) actual
  return (why,t.extra.count "poisoned",t.extra.count "called")

theorem conflict (hit : mismatch x b x.request.pattern x.request.actuals = some v) :
    ¬ expect x b := by
  rintro ⟨receiver,first,second,_⟩
  have pair : x.request.actuals = [x.request.receiver,x.request.extra] := rfl
  rw [pair,receiver,first,second,mismatch] at hit
  simp only [ne_eq,not_true_eq_false,ite_false] at hit
  cases hit

theorem escaped (start : Ready x b h)
    (miss : mismatch x b x.request.pattern x.request.actuals = some actual)
    (effect : abruptFormat x (localFrame h x) actual = some (why,t))
    (ed : Strings.Protocol.Edition) :
    Strings.Protocol.Executed ed (ops x b) x.request x.frame.heap
      (.throwValue (.primitive (.text why)),t) := by
  obtain ⟨_,_,_,pattern,read,valid,global,method⟩ := start.steps
  apply Strings.Protocol.run_iff.mp
  rw [Strings.Protocol.fetched_after_flags (i := x.pattern) rfl rfl rfl pattern read
    (Strings.MatchCreation.primitive valid ..) global]
  have callable : (ops x b).strings.conversion.callable h (.object x.function) = true :=
    (Bool.or_eq_true ..).mpr (.inl (decide_eq_true rfl))
  refine Strings.Protocol.fetch_iff.mpr (.normal method (.called (out :=
    (.throwValue (.primitive (.text why)),t)) rfl callable ?_))
  change (if (Objects.Value.object x.function) = .object x.function then
    some (applyBody x b h x.request.pattern x.request.actuals) else _) = _
  rw [ite_eq_left rfl,applyBody]
  dsimp only
  split
  next yes =>
    obtain ⟨recv,args,size⟩ := yes
    obtain ⟨first,tail⟩ := List.cons.inj args
    exact False.elim (conflict miss ⟨recv,first,(List.cons.inj tail).1,size⟩)
  next =>
    rw [failure,miss]
    unfold localFrame at effect
    rw [Option.bind_some,effect]

def Escaped (p : Program) (why : Text) (poisoned called : Nat) :=
  ∃ x h actual t, Prepared p.setup x ∧ Ready x p.body h ∧
    mismatch x p.body x.request.pattern x.request.actuals = some actual ∧
    ¬ expect x p.body ∧
    Strings.Coerced (StringPoison.ops x.frame).strings (localFrame h x) actual .string
      StringScripts.codec.asText (.throwValue (.primitive (.text why)),t) ∧
    t.extra.count "poisoned" = poisoned ∧ t.extra.count "called" = called ∧
    ∀ ed, Strings.Protocol.Executed ed (ops x p.body) x.request x.frame.heap
      (.throwValue (.primitive (.text why)),t)

theorem diagnosed (ok : diagnose p = some (why,n,m)) : Escaped p why n m := by
  rw [diagnose] at ok
  obtain ⟨x,init,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,found,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨actual,miss,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨⟨s,t⟩,effect,eq⟩ := Assign.bind_some_iff.mp next
  cases eq
  refine ⟨x,h,actual,t,prepared init,ready found,miss,conflict miss,?_,rfl,rfl,
    escaped (ready found) miss effect⟩
  rw [abruptFormat] at effect
  cases hit : Strings.toText (StringPoison.ops x.frame).strings (localFrame h x) actual with
  | none => rw [hit] at effect; cases effect
  | some pair =>
    rw [hit] at effect
    obtain ⟨result,u⟩ := pair
    cases result with
    | normal | typeError => cases effect
    | throwValue thrown =>
      cases thrown with
      | object | symbol => cases effect
      | primitive value =>
        cases value with
        | text => cases effect; exact Strings.coerce_iff.mp hit
        | _ => cases effect

def diagnostic (src : String) : Option (Text × Nat × Nat) := do
  let .ok ts := lexAll src | none
  let p ← parse ts
  diagnose p

theorem diagnostic_sound (ok : diagnostic src = some (why,n,m)) :
    ∃ ts p, lexAll src = .ok ts ∧ parse ts = some p ∧ Escaped p why n m := by
  rw [diagnostic] at ok
  split at ok
  next ts lex =>
    obtain ⟨p,read,good⟩ := Assign.bind_some_iff.mp ok
    exact ⟨ts,p,lex,read,diagnosed good⟩
  next => cases ok

end JsProof.Test262.StringReplacer
