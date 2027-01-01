import FlowInput

namespace UserProof
open JsProof.Flow
open JsProof.Objects (Search Descriptor)
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

abbrev m := FlowInput.program
def field := key "x"
def access := Descriptor.accessor (some 1) (some 2) true true

-- The lookup can reach an inherited getter. The original base is this.
def target (h : Heap) (i : Nat) : Prop :=
  Module.callableIn m h i = none ∧ Proxy.barrier h i field = none ∧
    ∃ owner, Search h i field h.nodes.length (some ⟨owner,access⟩)

def getter : Contract where
  name := "raise"
  pre := fun _ _ args => args = []
  post := fun h r _ out t => t = h ∧ out = .error (.throwValue r)

def setter := single "ignore" (fun v => v) (fun _ => True) (fun _ => .ok (flag false))

def read : Contract where
  name := "get"
  pre := fun h _ args => ∃ i, args = [.object i] ∧ target h i
  post := fun h _ args out t => t = h ∧ ∀ i, args = [.object i] → out = .error (.throwValue (.object i))

def write : Contract where
  name := "set"
  pre := fun h _ args => ∃ i v, args = [.object i,v] ∧ target h i
  post := fun h _ args out t => t = h ∧ ∀ i v, args = [.object i,v] → out = .ok v

def contracts := [getter,setter,read,write]
def first : Decl := ⟨"raise",[],true,[.raise .self]⟩
def second : Decl := ⟨"ignore",["value"],true,[.ret (.lit (flag false))]⟩
def third : Decl := ⟨"get",["box"],true,[.ret (.get (.ident "box") field)]⟩
def fourth : Decl := ⟨"set",["box","value"],true,[
  .ret (.assign (.get (.ident "box") field) (.ident "value"))]⟩

theorem live : ∃ h i, Extension m h ∧ validValue h (.object i) ∧ target h i := by
  have keyOK : field.Valid := (JsProof.Values.Datum.wellFormed_iff (.text [120])).mp rfl
  have descOK : validDescriptor m (Module.initial m).heap access := by
    constructor <;> intro i eq <;> cases eq <;> rfl
  obtain ⟨h,i,_,ext,valid,hit⟩ := Own.witness m field access keyOK descOK
  exact ⟨h,i,ext,valid,hit.ordinary,hit.path,i,hit.lookup⟩

theorem raise_ok : Satisfies m contracts first getter := by
  refine ⟨rfl,Contract.witness (args := []) (fun _ bad => by cases bad) rfl,?_⟩
  intro h r args pre
  change args = [] at pre
  subst args
  exact ⟨_,_,.read .done,rfl,rfl⟩

theorem ignore_ok : Satisfies m contracts second setter := by
  refine ⟨rfl,single_live (x := .undef) trivial trivial,?_⟩
  apply single_body (fun _ _ e => e)
  intro h r v _
  exact ⟨_,_,.done,rfl,rfl⟩

theorem get_ok : Satisfies m contracts third read := by
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨h,i,ext,val,path⟩ := live
    refine ⟨h,.undef,[.object i],⟨.inr ext,trivial,?_⟩,i,rfl,path⟩
    intro v mem
    cases List.mem_singleton.mp mem
    exact val
  · rintro h r _ ⟨i,rfl,ordinary,regular,j,path⟩
    let s : World := ⟨h,[Env.params third.params [.object i]],r⟩
    obtain ⟨out,t,call,post,_,_⟩ := raise_ok.invoke (s := s) (id := 1) (r := .object i)
      (args := []) rfl rfl rfl
    have err := post.2
    subst out
    have readAt := Runs.getter (s := s) (m := m) ordinary regular
      (j := j) (k := field) (e := true) (c := true) (setter := some 2) path call
    refine ⟨_,_,Runs.return_throw (Runs.member (.localValue rfl) readAt),post.1,?_⟩
    intro q eq
    cases eq
    rfl

theorem set_ok : Satisfies m contracts fourth write := by
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨h,i,ext,val,path⟩ := live
    refine ⟨h,.undef,[.object i,.undef],⟨.inr ext,trivial,?_⟩,i,.undef,rfl,path⟩
    intro v mem
    cases mem with
    | head => exact val
    | tail _ rest => cases List.mem_singleton.mp rest; trivial
  · rintro h r _ ⟨i,v,rfl,ordinary,regular,j,path⟩
    let s : World := ⟨h,[Env.params fourth.params [.object i,v]],r⟩
    obtain ⟨out,t,call,post,_,_⟩ := ignore_ok.invoke (s := s) (id := 2) (r := .object i)
      (args := [v]) rfl rfl ⟨v,rfl,trivial⟩
    have normal := post.2 v rfl trivial
    subst out
    have writeAt := Runs.setter (s := s) (m := m) ordinary regular
      (j := j) (k := field) (e := true) (c := true) (g := some 1) path call
    refine ⟨.ok v,t,Runs.returned ?_,post.1,?_⟩
    · exact Runs.assignMember (u := s) (z := s) (.localValue rfl) (.localValue rfl) writeAt
    · intro q w eq
      cases eq
      rfl

theorem checked : Verified m contracts :=
  ⟨(by intro h; cases h), (by decide +kernel),
    .cons raise_ok (.cons ignore_ok (.cons get_ok (.cons set_ok .nil)))⟩

end UserProof
