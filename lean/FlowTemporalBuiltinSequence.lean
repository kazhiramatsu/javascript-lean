import FlowTemporalBuiltinTag
import FlowSeries

/-!
Check the same subject in a list of independent observations. An
arbitrary successful prefix preserves the full world and the chosen
object, so the suffix can be run without re-binding a lexical alias.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBuiltinComposition
open Objects Objects.Temporal TemporalBuiltin
open GeneratorMeta (V key flag)
open IntrinsicOwn (Reads)
open TemporalWorld
open Flow (Runs)

variable {S : Type} {sys : Machine S} {w t : World S} {h : Heap S} {strict b : Bool}
  {global o : Object} {root i j : ObjectId} {calls : IntrinsicType.Callability}
  {ids : Parents} {p : TemporalBuiltin.Program} {q : Query} {v : V}

inductive Observation where
  | isExtensible (expected : Bool)
  | description (expected : Values.Text)
  | prototype (functionParent : Bool)
  | last (query : Query)

def step (calls : IntrinsicType.Callability) (ids : Parents) (i : ObjectId) :
    Observation → Code S Unit
  | .isExtensible b => extensible i b
  | .description name => display calls i (.primitive (.text name))
  | .prototype b => parent i (ids.pick b)
  | .last test => query calls i test

def Observed (h : Heap S) (calls : IntrinsicType.Callability) (ids : Parents) (i : ObjectId) :
    Observation → Prop
  | .isExtensible b => Extensible h i b
  | .description name => Display h calls i (.primitive (.text name))
  | .prototype b => Parent h i (ids.pick b)
  | .last test => Last h calls i test

variable {item : Observation} {xs ys : List Observation}

theorem step_iff :
    Runs sys (step calls ids i item) w () t ↔ Observed w.heap calls ids i item ∧ w = t := by
  cases item with
  | isExtensible => exact extensible_iff
  | description => exact display_iff
  | prototype => exact parent_iff
  | last => exact query_iff

def series (calls : IntrinsicType.Callability) (ids : Parents) (i : ObjectId)
    (xs : List Observation) : Code S Unit := Flow.Series.compile (step calls ids i) xs

def All (h : Heap S) (calls : IntrinsicType.Callability) (ids : Parents) (i : ObjectId) :
    List Observation → Prop
  | [] => True
  | x::xs => Observed h calls ids i x ∧ All h calls ids i xs

theorem series_iff : Runs sys (series calls ids i xs) w () t ↔
    All w.heap calls ids i xs ∧ w = t := by
  unfold series
  induction xs with
  | nil => rw [Flow.Series.empty,All,true_and]
  | cons head rest ih =>
    rw [Flow.Series.cons,All]
    constructor
    · rintro ⟨_,one,many⟩
      obtain ⟨current,rfl⟩ := step_iff.mp one
      obtain ⟨others,eq⟩ := ih.mp many
      exact ⟨⟨current,others⟩,eq⟩
    · rintro ⟨⟨current,others⟩,eq⟩
      exact ⟨_,step_iff.mpr ⟨current,rfl⟩,ih.mpr ⟨others,eq⟩⟩

theorem series_append : Trace (series calls ids i (xs ++ ys)) w () t ↔
    Trace (series calls ids i xs) w () w ∧ Trace (series calls ids i ys) w () t := by
  unfold series
  rw [trace_iff,trace_iff,trace_iff,Flow.Series.append]
  constructor
  · rintro ⟨_,one,two⟩
    cases (series_iff.mp one).2
    exact ⟨one,two⟩
  · rintro ⟨one,two⟩
    exact ⟨_,one,two⟩

def checks (p : TemporalBuiltin.Program) : List Observation :=
  [.isExtensible p.extensible,.description p.display,.prototype p.functionParent,.last p.last]

def compile (strict : Bool) (global : Object) (calls : IntrinsicType.Callability) (ids : Parents)
    (root i : ObjectId) (p : TemporalBuiltin.Program) : Code S Unit :=
  seq (TemporalWorld.path strict global root i p.target) (series calls ids i (checks p))

theorem compiled_iff : Runs sys (compile strict global calls ids root i p) w () t ↔
    Executed strict w.heap calls ids root i p ∧ w = t := by
  rw [compile,path_step,series_iff]
  constructor
  · rintro ⟨resolver,⟨ext,tag,proto,last,_⟩,eq⟩
    exact ⟨⟨resolver,ext,tag,proto,last⟩,eq⟩
  · rintro ⟨⟨resolver,ext,tag,proto,last⟩,eq⟩
    exact ⟨resolver,⟨ext,tag,proto,last,True.intro⟩,eq⟩

theorem executes_iff : Trace (compile strict global calls ids root i p) w () t ↔
    Executed strict w.heap calls ids root i p ∧ w = t :=
  trace_iff.trans compiled_iff

theorem append {next : Code S Unit} :
    Trace (seq (compile strict global calls ids root i p) next) w () t ↔
      Executed strict w.heap calls ids root i p ∧ Trace next w () t := by
  rw [trace_iff,seq_iff]
  constructor
  · rintro ⟨_,first,last⟩
    obtain ⟨ok,rfl⟩ := compiled_iff.mp first
    exact ⟨ok,trace_iff.mpr last⟩
  · rintro ⟨ok,rest⟩
    exact ⟨_,compiled_iff.mpr ⟨ok,rfl⟩,trace_iff.mp rest⟩

end JsProof.Test262.TemporalBuiltinComposition
