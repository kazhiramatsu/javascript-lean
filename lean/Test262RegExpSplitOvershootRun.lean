import Test262RegExpSplitOvershootSplit

/-! A Script with two distinct var bindings. Read the array's
length and the first two elements from the returned array itself. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitOvershoot
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpSplitRealm (initial loan)
open StringMatchIterator (species ctor)
open RegExpExec (execKey)
open RegExpExecArguments (read Saw saw)

structure Program where
  name : String
  dest : String
  cursor : Nat
  subject : Text
  length : Nat
  first : Text
  second : Text
  deriving Lean.ToExpr

def ready (p : Program) : Option (Accessor × World) := do
  let a ← GlobalVar.introduce globalId initial (key p.name)
  let b ← GlobalVar.introduce globalId a (key p.dest)
  let (r,h) := object b SpeciesConstructor.ctorKey
  let t ← place h p.name (.object r.id)
  if resolve t (loan ++ [RegExpBirth.lookup p.name r.id]) then some (r,t) else none

def Ready (p : Program) (r : Accessor) (t : World) :=
  ∃ a b h, (∀ strict, GlobalVar.Introduced globalId strict initial (key p.name) a ∧
      GlobalVar.Introduced globalId strict a (key p.dest) b) ∧
    object b SpeciesConstructor.ctorKey = (r,h) ∧ b.node r.id = none ∧
    Placed h p.name (.object r.id) t ∧ Resolved t (loan ++ [RegExpBirth.lookup p.name r.id])

theorem initialized (ok : ready p = some (r,t)) : Ready p r t := by
  unfold ready at ok
  obtain ⟨a,name,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,dest,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,set,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next path =>
    cases ok
    exact ⟨a,b,_,fun mode => ⟨GlobalVar.introduced name mode,GlobalVar.introduced dest mode⟩,
      rfl,b.allocate_fresh (proto 0),placed set,resolved path⟩
  next => cases ok

def inspect (p : Program) (h : World) (i : ObjectId) :=
  (RegExpBirth.lookup p.dest i).check h &&
  read h i Assign.lengthKey (.number (.ofNat p.length)) &&
  read h i (Assign.indexKey 0) (.text p.first) && read h i (Assign.indexKey 1) (.text p.second)

def Observed (p : Program) (h : World) (i : ObjectId) :=
  (RegExpBirth.lookup p.dest i).Read h ∧ Saw h i Assign.lengthKey (.number (.ofNat p.length)) ∧
    Saw h i (Assign.indexKey 0) (.text p.first) ∧ Saw h i (Assign.indexKey 1) (.text p.second)

theorem observed (ok : inspect p h i = true) : Observed p h i := by
  obtain ⟨prefix1,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prefix0,first⟩ := Bool.and_eq_true_iff.mp prefix1
  obtain ⟨binding,len⟩ := Bool.and_eq_true_iff.mp prefix0
  exact ⟨Lookup.read binding,saw len,saw first,saw last⟩

def run (p : Program) : Option World := do
  let (a,h) ← ready p
  let (x,m,v) ← start a h
  let (i,t) ← collect x p.cursor p.subject m v
  let u ← place t p.dest (.object i)
  if inspect p u i then some u else none

def check (p : Program) := Strings.allowed p.subject && (run p).isSome

def Verified (p : Program) :=
  ∃ a h x m v i t u, Ready p a h ∧ Started a h x m v ∧ Collected x p.cursor p.subject m v i t ∧
    RegExpSplit.Applied (ops x p.cursor) h (.object a.id) (text p.subject) .undef
      (.normal (.object i),t) ∧ RegExpArrayResult.Classified 1 i t ∧
    Placed t p.dest (.object i) u ∧ Observed p u i

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨small,done⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : run p with
  | none => rw [hit] at done; cases done
  | some w =>
    unfold run at hit
    obtain ⟨⟨a,h⟩,init,hit⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨x,m,v⟩,setup,hit⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,t⟩,out,hit⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨u,set,hit⟩ := Assign.bind_some_iff.mp hit
    split at hit
    next readBack =>
      have first := started setup
      have second := collected out
      have proof := split first second small
      exact ⟨a,h,x,m,v,i,t,u,initialized init,first,second,proof.1,proof.2,placed set,
        observed readBack⟩
    next => cases hit

end JsProof.Test262.RegExpSplitOvershoot
