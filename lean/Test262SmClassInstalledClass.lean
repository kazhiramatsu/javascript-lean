import Test262SmClassInstalledSyntax

/-!
Keep the global variable object and join method outside both class allocations. Install six ordinary or accessor closures per class with their original home IDs, then separately allocate the symbol-keyed generator and its iterator prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

open SmClassMembers (Entry Closure)
open TargetSuper (fresh origin)

abbrev globalId := 14
abbrev joinId := 15

def global : Object :=
  {prototype:=some 0,properties:=declarations.map fun s => (key s.cell,.data .undef true true false)}

def root : Store :=
  let p := SmSuperSpread.arrayProto.put (key "join") (.data (.object joinId) true false true)
  let h := SmClassMembers.start.setNode 4 p
  ((h.allocate global).2.allocate (fn 1 "join" 1)).2

theorem cells :
    root.node globalId = some global ∧
    ∀ s : Slot, global.own (key s.cell) = some (.data .undef true true false) := by
  refine ⟨rfl,?_⟩
  intro s;cases s <;> rfl

/-- Only shape and home-object installation are common. The dedicated
method body table is the source-derived Code indexed by Slot.offset. -/
def Slot.entry (s : Slot) : Entry := ⟨s.shared,s.kind,s.label,.empty⟩

def symbolEntry : Entry := ⟨false,.generator,"[Symbol.iterator]",.empty⟩
def ordinary := members.map Slot.entry

def membersOf (h : Store) (name : String) : SmClassMembers.State :=
  ⟨fresh origin name 0 h,[]⟩

def install (h : Store) (name : String) : Option Store := do
  let p := h.nodes.length
  let s ← SmClassMembers.install p (membersOf h name) ordinary
  let (f,t) := symbolEntry.allocate s.heap
  let (.normal _,u) ← Properties.applyOne .object t p SmSuperSpread.symbol
    (ClassStatic.Kind.generator.request f) | none
  pure u

def Installed (h : Store) (name : String) (u : Store) :=
  let p := h.nodes.length
  ∃ s, SmClassMembers.Installed p (membersOf h name) ordinary s ∧
    ∃ x, Properties.Applies .object (symbolEntry.allocate s.heap).2 p SmSuperSpread.symbol
      (ClassStatic.Kind.generator.request (symbolEntry.allocate s.heap).1) (.normal x,u)

theorem install_iff {h name u} : install h name = some u ↔ Installed h name u := by
  constructor
  · intro ok
    obtain ⟨s,done,ok⟩ := unpack ok
    obtain ⟨⟨r,t⟩,write,ok⟩ := unpack ok
    cases r with
    | normal x =>
      cases ok
      exact ⟨s,SmClassMembers.install_iff.mp done,x,Properties.applyOne_iff.mp write⟩
    | _ => cases ok
  · rintro ⟨s,done,_,write⟩
    exact repack (SmClassMembers.install_iff.mpr done)
      (repack (Properties.applyOne_iff.mpr write) rfl)

def class1 := root.nodes.length+1
def class2 := class1+10
def classes := [class1,class2]

def world : Option Store := do install (← install root "testClass") ""

def Established (h : Store) :=
  ∃ t, Installed root "testClass" t ∧ Installed t "" h

theorem world_iff {h} : world = some h ↔ Established h := by
  constructor
  · intro ok
    obtain ⟨_,first,second⟩ := unpack ok
    exact ⟨_,install_iff.mp first,install_iff.mp second⟩
  · rintro ⟨_,first,second⟩
    exact repack (install_iff.mpr first) (install_iff.mpr second)

def Slot.target (s : Slot) (c : Nat) := if s.shared then c else c-1
def Slot.identifier (s : Slot) (c : Nat) := c + s.offset

def identities (c : Nat) : List Closure :=
  (members.map fun s => ⟨s.identifier c,s.target c,s.entry⟩).reverse

theorem declarations_bound :
    let a := (install root "testClass").getD root
    let b := (install a "").getD root
    SmClassMembers.install (class1-1) (membersOf root "testClass") ordinary =
      some ⟨(SmClassMembers.install (class1-1) (membersOf root "testClass") ordinary).getD
      (membersOf root "testClass") |>.heap,identities class1⟩ ∧
    a.nodes.length+1 = class2 ∧ b.nodes.length = class2+9 ∧
    SmClassMembers.install (class2-1) (membersOf a "") ordinary =
      some ⟨(SmClassMembers.install (class2-1) (membersOf a "") ordinary).getD
      (membersOf a "") |>.heap,identities class2⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.SmClassInstalled
