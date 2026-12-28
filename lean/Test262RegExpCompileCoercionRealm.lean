import Test262RegExpCompileGuard

/-! A named conversion hook gets an own toString method which
throws a fresh instance of the harness error. The method's allocation
precedes evaluation of either reinitialization argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileCoercion
open Objects
open RegExpRecompile (Machine)
open RegExpCompileAlias (declare Declared declared)
open RegExpSetSite (Literal)
open RegExpIterator (globalId)
open StringScripts (getter)
open PrimitiveHome (key)

structure Setup where
  symbol : String
  subject : String
  source : Literal
  poison : String
  deriving Lean.ToExpr

def Setup.names (p : Setup) := [p.symbol,p.subject,p.poison]

def initial : Machine :=
  let m := RegExpRecompile.initial
  let g := (m.heap.node globalId).getD {}
  {m with heap := m.heap.setNode globalId (g.put (key "Test262Error") (BoxedBrand.link 5))}

def harness : RegExpMatch.Lookup := ⟨globalId,key "Test262Error",.object 5⟩

theorem installed : harness.Read initial.heap ∧ initial.heap.node 6 = some StringHook.errorPrototype :=
  ⟨RegExpMatch.Lookup.read rfl,rfl⟩

def poison : RegExpMatch.Fields :=
  [(Conversion.toStringKey,.method ⟨none,.raise⟩)]

def holder (m : Machine) (k : String) : Option (ObjectId × Machine) := do
  let (i,h) ← RegExpMatch.fields m.heap poison
  let t ← GlobalVar.place globalId h (key k) (.object i)
  return (i,{m with heap := t})

def Held (m : Machine) (k : String) (i : ObjectId) (t : Machine) :=
  ∃ h, RegExpMatch.fields m.heap poison = some (i,h) ∧ m.heap.node i = none ∧
    (∀ strict, GlobalVar.Placed globalId getter strict h (key k) (.object i) t.heap) ∧
    t.slots = m.slots

theorem held (ok : holder m k = some (i,t)) : Held m k i t := by
  unfold holder at ok
  cases eq : RegExpMatch.fields m.heap poison with
  | none => rw [eq] at ok;cases ok
  | some out =>
    obtain ⟨j,h⟩ := out
    rw [eq] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    obtain ⟨_,put,done⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,_,_,fresh,_⟩ := RegExpMatch.object_created eq
    cases done
    exact ⟨h,eq,fresh,GlobalVar.placed getter put,rfl⟩

structure Sites where
  subject : ObjectId
  poison : ObjectId

def prepare (p : Setup) : Option (Sites × Machine) := do
  let a ← declare initial p.names
  let b ← RegExpCompileGuard.symbol a (some p.symbol)
  let (i,u) ← RegExpRecompile.allocate b false p.source
  let v ← RegExpCompileAlias.put u p.subject .undef i
  let (j,t) ← holder v p.poison
  return (⟨i,j⟩,t)

def Prepared (p : Setup) (k : Sites) (t : Machine) :=
  ∃ a b u v, Declared initial p.names a ∧
    RegExpCompileGuard.Symbolic a (some p.symbol) b ∧
    RegExpRecompile.Allocated b false p.source k.subject u ∧
    RegExpCompileAlias.Put u p.subject .undef k.subject v ∧
    Held v p.poison k.poison t

theorem prepared (ok : prepare p = some (k,t)) : Prepared p k t := by
  obtain ⟨a,d,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,e,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,u⟩,x,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,y,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,w⟩,z,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨a,b,u,v,declared d,RegExpCompileGuard.symbolic e,RegExpRecompile.allocated x,
    RegExpCompileAlias.put_ok y,held z⟩

end JsProof.Test262.RegExpCompileCoercion
