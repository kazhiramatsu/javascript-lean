import FlowInput

namespace UserProof
open JsProof.Flow
open JsProof.Objects (Object Descriptor)
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

abbrev m := FlowInput.program

/-- Two disjoint input shapes determine the exact reply and heap.
The target may be the source, and keys include symbols. -/
inductive Copy (h : Heap) : List Val → Reply → Heap → Prop where
  | single {i j a b k v old e c w d} :
    Own m h j b k (.data v w true d) → b.ownKeys = [k] →
    Own m h i a k (.data old true e c) →
    Copy h [.object i,.object j] (.ok (.object i)) (updateOwn h i a k (.data v true e c))
  | partialWrite {i j a b k q x y old saved e c w d w' d' e' c'} :
    Own m h j b k (.data x w true d) → b.ownKeys = [k,q] →
    Own m h i a k (.data old true e c) → q ≠ k →
    Own m h j b q (.data y w' true d') → Own m h i a q (.data saved false e' c') →
    Copy h [.object i,.object j] (.error .typeError) (updateOwn h i a k (.data x true e c))

def copy : Contract where
  name := "copy"
  pre := fun h _ args => ∃ out t, Copy h args out t
  post := fun h _ args out t => Copy h args out t ∧
    ∀ reply after, Copy h args reply after → out = reply ∧ t = after

def contracts := [copy]
def stmt := Stmt.ret (.objectCall .assign [.ident "target",.ident "source"])
def entry (h : Heap) (r : Val) (args : List Val) : World :=
  ⟨h,[Env.params ["target","source"] args],r⟩

theorem run {h args out t} (data : Copy h args out t) (r : Val) :
    Runs (guarded m contracts) (Act.finishCall (execList m [stmt]))
      (entry h r args) out {entry h r args with heap := t} := by
  have params (i j : Nat) :
      let s := entry h r [.object i,.object j]
      Runs (guarded m contracts) (arguments m [.ident "target",.ident "source"])
        s (.ok [.object i,.object j]) s :=
    Runs.argumentsCons (.localValue rfl) (Runs.argumentsCons (.localValue rfl) .done)
  cases data with
  | @single i j a b k v old e c w d src order dst =>
    apply Runs.returned
    refine Runs.objectMethod rfl (params i j) ?_
    exact Transfer.one_key (s := entry h r [.object i,.object j]) src order dst
  | @partialWrite i j a b k q x y old saved e c w d w' d' e' c' src order dst ne next last =>
    apply Runs.returnedError (.inl rfl)
    refine Runs.objectMethod rfl (params i j) ?_
    exact Transfer.readonly_second (s := entry h r [.object i,.object j]) src order dst ne next last

def first := key "x"
def last := key "y"
def pair (x : Int) (w : Bool) : Object :=
  {properties := [(first,.fresh (big x)),(last,.data .undef w true false)]}

theorem pair_ok (h : Heap) (n : Int) (w : Bool) : RecordOK m h (pair n w) := by
  refine ⟨trivial,(by intro i eq; cases eq),?_,?_⟩
  · exact .cons (by intro q mem; cases List.mem_singleton.mp mem; exact (by decide : first ≠ last))
      (.cons (by intro _ mem; cases mem) .nil)
  · intro k d mem
    cases mem with
    | head => exact ⟨(JsProof.Values.Datum.wellFormed_iff (.text [120])).mp rfl,trivial⟩
    | tail _ tail =>
      cases List.mem_singleton.mp tail
      exact ⟨(JsProof.Values.Datum.wellFormed_iff (.text [121])).mp rfl,trivial⟩

def targetId := (Module.initial m).heap.nodes.length
def sourceId := targetId+1

/-- A genuinely changed property survives the exception. -/
theorem partial_live : ∃ h t, admissible m h .undef [.object targetId,.object sourceId] ∧
    Copy h [.object targetId,.object sourceId] (.error .typeError) t ∧
    h.node targetId = some (pair 0 false) ∧ t.node targetId = some (pair 1 false) := by
  let ext := ((Extension.initial m).allocate (pair_ok _ 0 false)).allocate (pair_ok _ 1 true)
  refine ⟨_,_,⟨.inr ext,trivial,?_⟩,Copy.partialWrite (k := first) (q := last)
    (x := big 1) (y := .undef) (old := big 0) (saved := .undef)
    (a := pair 0 false) (b := pair 1 true) (e := true) (c := true)
    (w := true) (d := true) (w' := true) (d' := false) (e' := true) (c' := false)
    ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ (by decide) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro v mem
  cases mem with
  | head => exact ⟨pair 0 false,rfl⟩
  | tail _ mem => cases List.mem_singleton.mp mem; exact ⟨pair 1 true,rfl⟩

theorem single_live : ∃ h t, admissible m h .undef [.object targetId,.object targetId] ∧
    Copy h [.object targetId,.object targetId] (.ok (.object targetId)) t := by
  let o : Object := {properties := [(first,.fresh .undef)]}
  have ok : RecordOK m (Module.initial m).heap o := by
    refine ⟨trivial,(by intro i eq; cases eq),.cons (by intro _ mem; cases mem) .nil,?_⟩
    intro k d mem
    cases List.mem_singleton.mp mem
    exact ⟨(JsProof.Values.Datum.wellFormed_iff (.text [120])).mp rfl,trivial⟩
  refine ⟨_,_,⟨.inr ((Extension.initial m).allocate ok),trivial,?_⟩,
    Copy.single (a := o) (b := o) (v := .undef) (old := .undef) (k := first)
      (e := true) (c := true) (w := true) (d := true) ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  intro v mem
  cases mem with
  | head => exact ⟨o,rfl⟩
  | tail _ mem => cases List.mem_singleton.mp mem; exact ⟨o,rfl⟩

theorem checked : Verified m contracts := by
  refine ⟨(by intro h; cases h), (by decide +kernel), .cons ⟨rfl,?_,?_⟩ .nil⟩
  · obtain ⟨h,t,adm,hit⟩ := single_live
    exact ⟨h,_,_,adm,_,t,hit⟩
  · rintro h r args ⟨out,t,data⟩
    refine ⟨out,_,run data r,data,?_⟩
    intro reply after other
    have same := (run data r).deterministic (run other r)
    exact ⟨same.1,congrArg World.heap same.2⟩

end UserProof
