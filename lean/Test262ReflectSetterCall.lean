import Test262ReflectSetterSyntax

/-! Enter the setter once with the receiver and the singleton argument
list supplied by [[Set]]. Arguments are only observed at length and
existing indices. Neither mapped parameters nor the arguments object
are assigned, and callee and @@iterator are not observable. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectSetter
open Objects
open DescriptorScripts (Store State V bindName)

def capture (h : Store) (this : V) (args : ObjectId) : List (String × Capture) → Option Store
  | [] => some h
  | (name,action)::xs => do
    let prior ← DescriptorScripts.lookup h name
    let next ← match action with
      | .receiver => some this
      | .actuals => some (.object args)
      | .increment => do
        let .primitive (.number n) := prior | none
        some (Objects.Value.primitive (.number (← CallbackScripts.exactAdd n (.ofNat 1))))
    capture (bindName h name next) this args xs

def frame (strict : Bool) (setter : Setter) (values : List V) (h : Store) (args : ObjectId) :=
  ArgumentScripts.setup strict ⟨setter.params,[],[]⟩ values h args

def body (h : Store) (setter : Setter) (this : V) (f : ArgumentScripts.Frame) : Option (V × Store) := do
  guard (setter.actions.all fun pair => !setter.params.contains pair.1)
  let t := {f.heap with extra := {f.heap.extra with locals := h.extra.locals}}
  let u ← capture t this f.id setter.actions
  return (.primitive setter.result,u)

def enter (strict : Bool) (setter : Setter) (this : V) (values : List V) (h : Store) :
    Option (V × Store) := do
  let (.normal (.object i),t) ← DescriptorScripts.actuals h values | none
  body h setter this (frame strict setter values t i)

theorem entered {strict : Bool} {s : Setter} {this reply : V} {values : List V} {h u : Store}
    (ok : enter strict s this values h = some (reply,u)) :
    ∃ i t, DescriptorScripts.actuals h values = some (.normal (.object i),t) ∧
      (frame strict s values t i).links =
        (if strict then [] else ArgumentScripts.aliases 0 s.params values) ∧
      body h s this (frame strict s values t i) = some (reply,u) := by
  obtain ⟨⟨tag,t⟩,actuals,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal v =>
    cases v with
    | object i => exact ⟨i,t,actuals,rfl,rest⟩
    | _ => cases rest
  | _ => cases rest

def calls (strict : Bool) (method : ObjectId) (s : Setter) : Calls State := fun fn this values h =>
  let invalid := {h with extra := {h.extra with invalid := true}}
  if fn == method then
    match enter strict s this values h with
    | some (reply,t) => (.normal reply,t)
    | none => (.typeError,invalid)
  else (.typeError,invalid)

def ops (strict : Bool) (method : ObjectId) (s : Setter) : Reflection.Ops State :=
  {ReflectData.ops with dispatch := Reflection.ordinary DescriptorScripts.root (calls strict method s)}

def arguments (key : Values.Text) (v : V) : Option ObjectId → List V
  | none => [.primitive (.text key),v]
  | some i => [.primitive (.text key),v,.object i]

theorem reflected {strict : Bool} {method target owner : ObjectId} {s : Setter} {h t : Store}
    {key : Values.Text} {v reply : V} {r : Option ObjectId}
    (found : Search h target (.string key) h.nodes.length
      (some ⟨owner,.accessor none (some method) false false⟩))
    (run : enter strict s (.object (r.getD target)) [v] h = some (reply,t)) :
    Reflection.Executes (ops strict method s) h .write (.object target) (arguments key v r)
      (.normal (.primitive (.flag true)),t) := by
  have called : calls strict method s method (.object (r.getD target)) [v] h = (.normal reply,t) := by
    unfold calls
    rw [ite_eq_left (show (method == method) = true from Nat.beq_refl _),run]
  have written : Objects.Set (calls strict method s) h target (.string key) v
      (.object (r.getD target)) h.nodes.length (.normal true,t) := by
    refine ⟨_,found,?_⟩
    have setter := @Write.setter State (calls strict method s) h (.string key) v (.object (r.getD target))
      none method false false
    rw [called] at setter
    exact setter
  have bodyOk : Reflection.ordinary DescriptorScripts.root (calls strict method s) h target
      (.write (.string key) v (.object (r.getD target))) =
        some (.normal (.primitive (.flag true)),t) :=
    Reflection.performed_iff.mpr ⟨_,written,rfl⟩
  apply Reflection.run_iff.mp
  cases r <;> exact bodyOk

end JsProof.Test262.ReflectSetter
