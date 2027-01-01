import FlowInput

namespace UserProof
open JsProof.Flow
open JsProof.Objects (Object Descriptor)
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option backward.match.sparseCases false

abbrev m := FlowInput.program
def field := key "x"
def installed := Descriptor.accessor (some 1) (some 2) false false

def getter : Contract where
  name := "receiver"
  pre := fun _ _ args => args = []
  post := fun h r _ result t => result = .ok r ∧ t = h

def setter := single "reject" (fun x => x) (fun _ => True) (fun x => .error (.throwValue x))

def install : Contract where
  name := "install"
  pre := fun h _ args => Extension m h ∧ ∃ i o v,
    args = [.object i,v] ∧ Vacant m h i o field
  post := fun h _ args result t => ∃ i o v,
    args = [.object i,v] ∧ Vacant m h i o field ∧
    result = .error (.throwValue v) ∧ t = Access.installed h i o field 1 2 ∧
    Own m t i (o.put field installed) field installed ∧
    (∀ q, q ≠ field → (o.put field installed).own q = o.own q) ∧
    (∀ j old, j ≠ i → h.node j = some old → t.node j = some old)

def contracts := [getter,setter,install]
def first : Decl := ⟨"receiver",[],true,[.ret .self]⟩
def second : Decl := ⟨"reject",["value"],true,[.raise (.ident "value")]⟩
def args : List Expr := [.ident "box",.lit (keyValue field),
  Access.attr (.ident "receiver") (.ident "reject")]
def third : Decl := ⟨"install",["box","value"],true,[
  .expr (.objectCall .define args),
  .ret (.assign (.get (.get (.ident "box") field) field) (.ident "value"))]⟩

theorem receiver_ok : Satisfies m contracts first getter := by
  refine ⟨rfl,Contract.witness (args := []) (fun _ bad => by cases bad) rfl,?_⟩
  rintro h r _ rfl
  exact ⟨.ok r,_,Runs.returned (.read .done),rfl,rfl⟩

theorem reject_ok : Satisfies m contracts second setter := by
  refine ⟨rfl,single_live (x := .undef) trivial trivial,?_⟩
  apply single_body (fun _ _ e => e)
  intro h r v _
  exact ⟨.error (.throwValue v),_,.read .done,rfl,rfl⟩

def entry (h : Heap) (r : Val) (i : Nat) (v : Val) : World :=
  ⟨h,[Env.params third.params [.object i,v]],r⟩

theorem define {h i o} (ext : Extension m h) (slot : Vacant m h i o field)
    (r v : Val) :
    Runs (guarded m contracts) (eval m (.objectCall .define args))
      (entry h r i v) (.ok (.object i))
      {entry h r i v with heap := Access.installed h i o field 1 2} := by
  let s := entry h r i v
  let t := extend s (Access.pair 1 2)
  have values : Runs (guarded m contracts) (arguments m args) s
      (.ok [.object i,keyValue field,.object h.nodes.length]) t := by
    refine Runs.argumentsCons (u := s) (.localValue rfl)
      (Runs.argumentsCons (u := s) .done (Runs.argumentsCons (u := t) ?_ .done))
    exact Access.literal (s := s) (g := 1) (p := 2) rfl rfl (.localValue rfl) (.localValue rfl)
  exact Runs.objectMethod rfl values (Access.define (s := s) (g := 1) (p := 2) ext slot rfl rfl)

theorem access {s : World} {i o v}
    (hit : Own m s.heap i o field installed)
    (box : Module.lookup m s "box" = some (.object i))
    (input : Module.lookup m s "value" = some v) :
    Runs (guarded m contracts)
      (eval m (.assign (.get (.get (.ident "box") field) field) (.ident "value")))
      s (.error (.throwValue v)) s := by
  obtain ⟨reply,t,call,⟨same,ht⟩,env,recv⟩ := receiver_ok.invoke
    (s := s) (id := 1) (r := .object i) (args := []) rfl rfl rfl
  have eq : t = s := by cases t; cases s; cases ht; cases env; cases recv; rfl
  subst reply t
  have read := Runs.getter (m := m) (k := field) (s := s) (g := 1)
    (setter := some 2) (e := false) (c := false) hit.ordinary hit.regular hit.lookup call
  obtain ⟨result,u,thrown,post,env',recv'⟩ := reject_ok.invoke
    (s := s) (id := 2) (r := .object i) (args := [v]) rfl rfl ⟨v,rfl,trivial⟩
  have heap := post.1
  have out := post.2 v rfl trivial
  have eq' : u = s := by cases u; cases s; cases heap; cases env'; cases recv'; rfl
  subst result u
  have write := Runs.setter (m := m) (k := field) (s := s) (g := some 1)
    (setter := 2) (e := false) (c := false) hit.ordinary hit.regular hit.lookup thrown
  exact Runs.assignMemberError (Runs.member (.localValue box) read) (.localValue input) write

theorem install_ok : Satisfies m contracts third install := by
  refine ⟨rfl,?_,?_⟩
  · have ok : RecordOK m (Module.initial m).heap {} :=
      ⟨trivial,(by intro _ bad; cases bad),.nil,(by intro _ _ bad; cases bad)⟩
    have ext := (Extension.initial m).allocate ok
    let fresh := (Module.initial m).heap.nodes.length
    refine ⟨_,.undef,[.object fresh,.undef],⟨.inr ext,trivial,?_⟩,ext,fresh,{},.undef,rfl,
      ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩⟩
    intro x mem
    cases mem with
    | head => exact ⟨{},rfl⟩
    | tail _ tail => cases List.mem_singleton.mp tail; trivial
  · rintro h r _ ⟨ext,i,o,v,rfl,slot⟩
    let t := {entry h r i v with heap := Access.installed h i o field 1 2}
    have hit := (slot.extend (Access.pair 1 2)).after installed
    apply wp.statement (t := t) (Runs.discard (define ext slot r v))
    refine ⟨.error (.throwValue v),t,Runs.return_throw (access (s := t) hit rfl rfl),
      i,o,v,rfl,slot,rfl,rfl,hit,fun _ ne => o.own_put_other ne _,?_⟩
    intro j old ne node
    exact (JsProof.Objects.Heap.node_setNode_other _ ne _).trans
      (JsProof.Objects.Heap.allocate_preserves node _)

theorem checked : Verified m contracts :=
  ⟨(by intro h; cases h),(by decide +kernel),
    .cons receiver_ok (.cons reject_ok (.cons install_ok .nil))⟩

end UserProof
