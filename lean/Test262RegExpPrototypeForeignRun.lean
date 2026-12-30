import Test262RegExpPrototypeForeignRead
import ObjectArrayCreate

/-! A dense array with its standard values iterator is consumed from
index zero to its full length. The freshly allocated descriptors and
local TypeErrors remain on the heap across loop iterations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeForeign
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)

def entries (xs : List Text) : Arrays.Slots :=
  xs.map (fun s => some (.primitive (.text s)))

def known (s : Text) := fields.any (fun f => decide (f.key = .string s))

def check (p : Program) : Bool :=
  decide ((entries p.names).length ≤ Arrays.maxLength) &&
    p.names.all known &&
    Harness.same (.text (GeneratorMeta.ascii "function")) (.text p.kind) &&
    Harness.same (.flag true) (.flag p.caught) &&
    Harness.same (.text []) (.text p.flags) &&
    Harness.same (.text rendered) (.text p.result)

theorem found (s : Text) (xs : List Field)
    (ok : xs.any (fun f => decide (f.key = .string s)) = true) :
    ∃ f : Field, f.key = .string s := by
  induction xs with
  | nil => cases ok
  | cons f xs ih =>
    rw [List.any_cons] at ok
    by_cases eq : f.key = .string s
    · exact ⟨f,eq⟩
    · rw [decide_eq_false eq] at ok
      exact ih ok

def Ready (a : Object) (i : Nat) (xs : List Text) : Prop :=
  i + (entries xs).length ≤ Arrays.maxLength ∧
  Arrays.lengthOf a = some (i + (entries xs).length,true) ∧
  ∀ j, i + j < Arrays.maxLength →
    a.own (Assign.indexKey (i+j)) = (Arrays.slot (entries xs) j).map Descriptor.fresh

theorem ready {xs : List Text} (bound : (entries xs).length ≤ Arrays.maxLength)
    (ok : Arrays.literal parent (entries xs) = some a) :
    Ready a 0 xs := by
  unfold Ready
  rw [Nat.zero_add]
  refine ⟨bound,(Arrays.literal_length ok).1,?_⟩
  intro j
  rw [Nat.zero_add]
  exact Arrays.literal_slot ok j

theorem advance (stage : Ready a i (s :: xs)) :
    a.own (Assign.indexKey i) = some (Descriptor.fresh (.primitive (.text s))) ∧
    Ready a (i+1) xs := by
  obtain ⟨bound,len,slots⟩ := stage
  change i + ((entries xs).length + 1) ≤ Arrays.maxLength at bound
  change Arrays.lengthOf a = some (i + ((entries xs).length + 1),true) at len
  rw [← Nat.add_assoc] at bound
  have lt := Nat.lt_of_le_of_lt (Nat.le_add_right i (entries xs).length) bound
  refine ⟨slots 0 lt,?_⟩
  unfold Ready
  rw [Nat.add_assoc,Nat.add_comm 1 (entries xs).length]
  refine ⟨?_,len,?_⟩
  · rw [← Nat.add_assoc];exact bound
  · intro j
    rw [Nat.add_assoc,Nat.add_comm 1 j]
    exact slots (j+1)

inductive ForEach (render : Render) (a : Object) (id : ObjectId) :
    Nat → List Text → World → World → Prop where
  | done : h.node id = some a → Arrays.lengthOf a = some (i,true) →
      ForEach render a id i [] h h
  | step (f : Field) :
      h.node id = some a → Arrays.lengthOf a = some (n,true) → i < n →
      Reads h id (Assign.indexKey i) (.primitive (.text s)) →
      f.key = .string s →
      Borrowed h .home f.key (f.getter .home) t →
      direct render (f.getter .home) Side.guest.rx [] t = (.typeError,t) →
      HasInstance.ResultOf instanceOps (t.allocate typeError).2 (.object (Side.home.atId 5))
        (.object (t.allocate typeError).1) (.normal true,(t.allocate typeError).2) →
      ForEach render a id (i+1) xs (t.allocate typeError).2 u →
      ForEach render a id i (s :: xs) h u

theorem loop {id : ObjectId} (root : Rooted h) (render : Render) (node : h.node id = some a)
    (stage : Ready a i xs) (ok : xs.all known = true) :
    ∃ t, ForEach render a id i xs h t ∧ Rooted t := by
  induction xs generalizing i h with
  | nil => exact ⟨h,.done node stage.2.1,root⟩
  | cons s xs ih =>
    obtain ⟨yes,rest⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨f,field⟩ := found s fields yes
    obtain ⟨entry,next⟩ := advance stage
    obtain ⟨t,borrowed⟩ := takeField root .home f
    obtain ⟨_,_,fresh,_⟩ := borrowed.descriptor
    have read := IntrinsicOwn.reads (v := .primitive (.text s)) (w := true)
      (e := true) (c := true) node entry
    have lt : i < i + (entries (s :: xs)).length :=
      Nat.lt_succ_of_le (Nat.le_add_right i (entries xs).length)
    obtain ⟨u,steps,keep⟩ := ih (Rooted.extend borrowed.keeps typeError)
      (Heap.allocate_preserves (fresh.preserves node) typeError) next rest
    exact ⟨u,.step f node stage.2.1 lt read field borrowed (different _ _ _) (caught borrowed.keeps) steps,keep⟩

structure Tail (render : Render) (t u : World) : Prop where
  descriptor : Borrowed t .home Strings.Protocol.flags (Side.home.atId 7) u
  flags : RegExpFlags.Executed (direct render) 1 u Side.guest.rx (.normal (.primitive (.text [])),u)
  method : Reads u Side.home.proto (key "toString") (.object (Side.home.atId 17))
  call : ∀ op, Get op u (Side.home.atId 17) (key "call") (.object (Side.home.atId 17)) 2
    (.normal (.object (Side.home.atId 2)),u)
  string : RegExpToString.Executed (unitOps render) u Side.guest.rx (.normal rendered,u)

theorem tail (render : Render) (root : Rooted h) : ∃ u, Tail render h u := by
  obtain ⟨u,borrowed⟩ := takeFlags root .home
  have stable : Rooted u := borrowed.keeps
  have fn : start.node (Side.home.atId 17) = some ⟨some (Side.home.atId 1),true,[]⟩ := rfl
  have fp : start.node (Side.home.atId 1) =
    some ⟨some (Side.home.atId 0),true,[(key "call",method .home 2)]⟩ := rfl
  refine ⟨u,borrowed,aggregate stable _ _,?_,?_,display stable _ _⟩
  · exact IntrinsicOwn.reads (stable (prototype .home).1)
      (w := true) (e := false) (c := true) rfl
  · intro op
    exact ⟨_,.parent (stable fn) rfl rfl (.own (stable fp) (d := method .home 2) rfl),.data⟩

structure Verified (p : Program) : Prop where
  globals : ∀ r, Published r
  distinct : Side.home.proto ≠ Side.guest.proto
  trace : ∀ (render : Render) (parent : Option ObjectId), ∃ a t u,
    Arrays.literal parent (entries p.names) = some a ∧
    ForEach render a (start.allocate a).1 0 p.names (start.allocate a).2 t ∧ Tail render t u
  kind : Harness.same (.text (GeneratorMeta.ascii "function")) (.text p.kind) = true
  localError : Harness.same (.flag true) (.flag p.caught) = true
  flags : Harness.same (.text []) (.text p.flags) = true
  result : Harness.same (.text rendered) (.text p.result) = true

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨all,shown⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨prev,fs⟩ := (Bool.and_eq_true _ _).mp all
  obtain ⟨first,err⟩ := (Bool.and_eq_true _ _).mp prev
  obtain ⟨both,kind⟩ := (Bool.and_eq_true _ _).mp first
  obtain ⟨good,names⟩ := (Bool.and_eq_true _ _).mp both
  refine ⟨published,separate 4 4 (by decide),?_,kind,err,fs,shown⟩
  intro render parent
  have bound := of_decide_eq_true good
  let a := Arrays.build parent (entries p.names).length (entries p.names)
  have arr : Arrays.literal parent (entries p.names) = some a := ite_eq_left bound
  obtain ⟨t,trace,keep⟩ := loop (Rooted.extend initial a) render (start.node_allocate a) (ready bound arr) names
  obtain ⟨u,last⟩ := tail render keep
  exact ⟨a,t,u,arr,trace,last⟩

end JsProof.Test262.RegExpPrototypeForeign
