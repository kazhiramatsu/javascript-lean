import Test262RegExpRecompileSyntax

/-! Project a fresh Annex B realm. Each literal or primitive-string
construction allocates through the same checked initializer. Only a
constructor expression performs a separate global RegExp lookup. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRecompile
open Objects
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup)
open PrimitiveHome (key)
open RegExpSetSite (Literal createRx Entered entered)
open StringScripts (World proto)

def methodId := RegExpSource.initial.heap.nodes.length
def displayId := methodId + 1
def defineId := methodId + 2
def syntaxId := methodId + 3

def initial : Machine :=
  let h := RegExpSource.initial.heap
  let base := (h.node StringFlags.prototype).getD {}
  let o := (h.node RegExpSource.objectCtor).getD {}
  let g := (h.node globalId).getD {}
  let holder := (base.put (key "compile") (BoxedBrand.link methodId)).put
    (key "toString") (BoxedBrand.link displayId)
  let t := ((h.setNode StringFlags.prototype holder).setNode RegExpSource.objectCtor
    (o.put (key "defineProperty") (BoxedBrand.link defineId))).setNode globalId
      (g.put (key "SyntaxError") (BoxedBrand.link syntaxId))
  ⟨{t with nodes := t.nodes ++ List.replicate 4 (proto functionPrototype)},fun _ => none⟩

def method (i : ObjectId) : Lookup := ⟨i,key "compile",.object methodId⟩
def display (i : ObjectId) : Lookup := ⟨i,key "toString",.object displayId⟩
def definePath : List Lookup :=
  [⟨globalId,key "Object",.object RegExpSource.objectCtor⟩,
   ⟨RegExpSource.objectCtor,key "defineProperty",.object defineId⟩]
def label (error : String) (i : ObjectId) : Lookup := ⟨globalId,key error,.object i⟩

theorem pristine :
    (method StringFlags.prototype).Read initial.heap ∧
    (display StringFlags.prototype).Read initial.heap ∧
    RegExpMatch.Resolved initial.heap definePath ∧
    (label "SyntaxError" syntaxId).Read initial.heap ∧
    (label "TypeError" RegExpSource.typeError).Read initial.heap :=
  ⟨Lookup.read rfl,Lookup.read rfl,RegExpMatch.resolved rfl,Lookup.read rfl,Lookup.read rfl⟩

def realm (m : Machine) : StringFlags.Realm := ⟨m.heap,{}⟩

def allocate (m : Machine) (ctor : Bool) (x : Literal) : Option (ObjectId × Machine) := do
  if !ctor || RegExpModifier.ctorName.check m.heap then
    let (p,i,u) ← createRx language (realm m) x
    if (m.slots i).isNone then
      return (i,m.install i ⟨x.pattern,x.flags,p⟩ u.heap)
    else none
  else none

structure Allocated (m : Machine) (ctor : Bool) (x : Literal)
    (i : ObjectId) (t : Machine) : Prop where
  intrinsic : ctor = true → RegExpModifier.ctorName.Read m.heap
  enters : ∃ p u, Entered language (realm m) x p i u ∧ t.heap = u.heap ∧
    t.slots i = some ⟨x.pattern,x.flags,p⟩
  fresh : m.slots i = none
  keep : ∀ j, j ≠ i → t.slots j = m.slots j

theorem allocated (ok : allocate m ctor x = some (i,t)) : Allocated m ctor x i t := by
  unfold allocate at ok
  split at ok
  next path =>
    obtain ⟨⟨p,j,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    dsimp only at done
    split at done
    next fresh =>
      cases done
      refine ⟨?_,⟨p,u,entered hit,rfl,Objects.RegExpRecompile.here _ _ _ _⟩,?_,
        fun _ ne => Objects.RegExpRecompile.other _ _ _ ne⟩
      · intro yes
        rw [yes] at path
        exact Lookup.read path
      · cases seen : m.slots i with
        | none => rfl
        | some => rw [seen] at fresh;cases fresh
    next => cases done
  next => cases ok

def start (name : String) (x : Literal) : Option (ObjectId × Machine) := do
  let a ← RegExpBirth.declare (realm initial) name
  let (i,m) ← allocate {initial with heap := a.heap} false x
  let h ← GlobalVar.place globalId m.heap (key name) (.object i)
  return (i,{m with heap := h})

def Started (name : String) (x : Literal) (i : ObjectId) (t : Machine) :=
  ∃ a m, RegExpBirth.Declared (realm initial) name a ∧
    Allocated {initial with heap := a.heap} false x i m ∧ t.slots = m.slots ∧
    ∀ strict, GlobalVar.Placed globalId StringScripts.getter strict m.heap
      (key name) (.object i) t.heap

theorem started (ok : start name x = some (i,t)) : Started name x i t := by
  obtain ⟨a,decl,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,m⟩,make,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,set,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨a,m,RegExpBirth.declared decl,allocated make,rfl,GlobalVar.placed StringScripts.getter set⟩

end JsProof.Test262.RegExpRecompile
