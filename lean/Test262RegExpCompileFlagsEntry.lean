import ObjectGlobalBinding
import ObjectRegExpFlagSpelling
import Test262RegExpRecompile

/-! Empty alternatives and an empty noncapturing group both compile to
epsilon. No subject is searched by this profile. Only construction,
reinitialization and inherited property access are observed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileFlags
open Objects
open Values (Text)
open RegExpRecompile (Machine initial realm)
open RegExpSetSite (Literal createRx Entered entered)
open PrimitiveHome (key)

def rule (f : Text) : Objects.RegExpContext.Rule :=
  ⟨.basic .empty,0,f.contains 103,f.contains 121,⟨f.contains 105,f.contains 109,f.contains 115⟩⟩

def derive (s f : Text) : Option RegExpCell.Rule :=
  if (s.isEmpty || decide (s = RegExpDisplay.empty)) && RegExpSpelling.legal f then
    some (.units (rule f))
  else none

theorem epsilon (good : derive s f = some p) :
    (s = [] ∨ s = RegExpDisplay.empty) ∧ RegExpSpelling.Compiles f ∧
    p = .units (rule f) ∧ ∀ subject,
      Objects.RegExpContext.compile subject (rule f).modes (rule f).body = RegExpCore.epsilon := by
  unfold derive at good
  split at good
  next h =>
    cases good
    obtain ⟨src,flags⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_,RegExpSpelling.compiled flags,rfl,fun _ => rfl⟩
    cases s with
    | nil => exact .inl rfl
    | cons => exact .inr (of_decide_eq_true src)
  next => cases good

def language : RegExpSetSite.Language RegExpCell.Rule :=
  {RegExpCell.language with compile := derive}

def engine : Objects.RegExpRecompile.Runtime RegExpCell.Rule StringScripts.State :=
  {RegExpRecompile.runtime with classify := fun s f => (derive s f).map .valid}

def make (x : Literal) : Option (ObjectId × Machine) := do
  let (p,i,u) ← createRx language (realm initial) x
  return (i,initial.install i ⟨x.pattern,x.flags,p⟩ u.heap)

def Made (x : Literal) (i : ObjectId) (m : Machine) :=
  ∃ p u, Entered language (realm initial) x p i u ∧ m.heap = u.heap ∧
    m.slots i = some ⟨x.pattern,x.flags,p⟩ ∧
    ∀ j, j ≠ i → m.slots j = none

theorem made (ok : make x = some (i,m)) : Made x i m := by
  obtain ⟨⟨p,j,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨p,u,entered hit,rfl,Objects.RegExpRecompile.here _ _ _ _,
    fun _ ne => Objects.RegExpRecompile.other initial _ _ ne⟩

def env : TopLevel.Env := ⟨(initial.heap.node RegExpIterator.globalId).getD {},[]⟩

def Lexical (name : String) (i : ObjectId) :=
  ∀ strict, ∃ a b, env.declare (.script strict) (key name) .mutable = some a ∧
    a.read (.script strict) (key name) = none ∧
    a.initialize (key name) (.object i) = some b ∧
    b.read (.script strict) (key name) = some (.object i)

theorem lexical (name : String) (i : ObjectId) : Lexical name i :=
  fun strict => ⟨_,_,rfl,TopLevel.read_head env (.script strict) _ ⟨none,true⟩,
    TopLevel.initialize_head env _ _ _,TopLevel.read_head _ _ _ _⟩

end JsProof.Test262.RegExpCompileFlags
