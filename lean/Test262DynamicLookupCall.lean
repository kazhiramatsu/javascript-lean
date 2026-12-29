import Test262DynamicLookupFactory

/-! For a plain call, the generated non-strict function binds an
undefined thisArgument to the global object. It carries global
environment identity, not a captured copy of the object's properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLookup
open Objects
open DescriptorScripts (V prototypeKey)

def raised (h : World) : Outcome State V :=
  let (e,t) := h.allocate {prototype := some errorProto}
  (.throwValue (.object e),t)

def resolve (h : World) : Target → Option (Outcome State V)
  | .property x => do return (.normal (← access h globalId x),h)
  | .bare x => do
    match ← peek h globalId x with
    | none => return raised h
    | some v => return (.normal v,h)

theorem unbound {h : World} {x : String} (missing : peek h globalId x = some none) :
    Search h globalId (BoundInvocation.key x) 1 none ∧
    resolve h (.bare x) = some (raised h) ∧
    resolve h (.property x) = some (.normal .undef,h) := by
  refine ⟨(absent missing).1,?_,?_⟩
  · rw [resolve,missing]; rfl
  · rw [resolve,access,missing]; rfl

theorem bound {h : World} {x : String} {v : V} (hit : peek h globalId x = some (some v)) :
    Get inert h globalId (BoundInvocation.key x) (.object globalId) 1 (.normal v,h) ∧
    resolve h (.bare x) = some (.normal v,h) ∧
    resolve h (.property x) = some (.normal v,h) := by
  refine ⟨found hit,?_,?_⟩
  · rw [resolve,hit]; rfl
  · rw [resolve,access,hit]; rfl

def noBox : Assign.Boxing State := fun _ _ => none

theorem global_this (h : World) :
    ArrayCallback.BindsThis noBox globalId h false .undef (.object globalId) h :=
  ArrayCallback.bindThis_iff.mp rfl

def write (h : World) : Option (String × Values.Datum) → Option World
  | none => some h
  | some (key,d) => property h key (.primitive d)

def enter (h : World) (b : Body) : Option (Outcome State V) := do
  let (.object _,t) ← ArrayCallback.bindThis noBox globalId false h .undef | none
  let u ← write t b.effect
  resolve u b.target

def call (h : World) (name : String) : Option (Outcome State V) := do
  let some (.object i) ← peek h globalId name | none
  let code ← h.extra.lookup i
  enter h code

def Wrote (h : World) (effect : Option (String × Values.Datum)) (t : World) : Prop :=
  match effect with
  | none => t = h
  | some (x,d) =>
    Set inert h globalId (BoundInvocation.key x) (.primitive d) (.object globalId) 1
      (.normal true,t)

def Called (h : World) (name : String) (out : Outcome State V) : Prop :=
  ∃ i b u, peek h globalId name = some (some (.object i)) ∧
    h.extra.lookup i = some b ∧
    ArrayCallback.BindsThis noBox globalId h false .undef (.object globalId) h ∧
    Wrote h b.effect u ∧ resolve u b.target = some out

theorem write_iff {h e t} : write h e = some t ↔ Wrote h e t := by
  cases e with
  | none => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  | some p => cases p; exact property_iff

theorem call_iff {h x out} : call h x = some out ↔ Called h x out := by
  constructor
  · intro ok
    obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | none => cases rest
    | some v =>
      cases v with
      | object i =>
        obtain ⟨b,slot,done⟩ := Assign.bind_some_iff.mp rest
        change write h b.effect >>= (fun u => resolve u b.target) = some out at done
        obtain ⟨u,updated,last⟩ := Assign.bind_some_iff.mp done
        exact ⟨i,b,u,read,slot,global_this _,write_iff.mp updated,last⟩
      | _ => cases rest
  · rintro ⟨i,b,u,read,slot,_,updated,last⟩
    rw [call,read]
    change (h.extra.lookup i >>= enter h) = _
    rw [slot]
    change write h b.effect >>= (fun state => resolve state b.target) = some out
    exact Assign.bind_some_iff.mpr ⟨u,write_iff.mpr updated,last⟩

def errorOps : HasInstance.Ops State :=
  ⟨fun _ i => i == refError,fun _ _ => none,fun _ _ _ => none,
    fun h i => Objects.get inert h i prototypeKey (.object i) 1,HasInstance.ordinaryWalk⟩

def caught (h : World) (e : V) : Option World := do
  guard (resolves h refError FunctionInstance.hook FunctionInstance.method)
  let (.normal true,t) ← HasInstance.run errorOps h (.object refError) e | none
  return t

theorem caught_iff {h e t} :
    caught h e = some t ↔
      Get inert h refError FunctionInstance.hook (.object refError) 2
        (.normal (.object FunctionInstance.method),h) ∧
      HasInstance.ResultOf errorOps h (.object refError) e (.normal true,t) := by
  constructor
  · intro ok
    obtain ⟨seen,rest⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨⟨r,u⟩,done,last⟩ := Assign.bind_some_iff.mp rest
    refine ⟨resolves_iff.mp seen,HasInstance.run_iff.mp ?_⟩
    cases r with
    | normal b => cases b <;> cases last; exact done
    | _ => cases last
  · rintro ⟨hook,test⟩
    rw [caught,resolves_iff.mpr hook]
    change (HasInstance.run errorOps h (.object refError) e >>= _) = _
    rw [HasInstance.run_iff.mpr test]
    rfl

end JsProof.Test262.DynamicLookup
