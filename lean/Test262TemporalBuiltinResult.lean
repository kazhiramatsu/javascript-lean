import Test262TemporalBuiltinRun

/-!
A single admitted script runs on every heap with the required paths
and standard slots. A finite model witnesses each set of hypotheses.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TemporalBuiltin
open Objects
open GeneratorMeta (V str key ascii flag)

def Executed {S : Type} (strict : Bool) (h : Heap S) (calls : IntrinsicType.Callability)
    (ids : Parents) (root i : ObjectId) (p : Program) : Prop :=
  Resolved strict h root i p.target ∧
  IntrinsicIntegrity.API.extensible.exec Integrity.ordinary h (.object i) =
    some (.normal (flag p.extensible),h) ∧
  (∀ r call, Tagging.run (operations r call calls) h (.object i) =
    some (.normal (.primitive (.text p.display)),h)) ∧
  (∀ r, Lineage.objectGet r h (.object i) =
    some (.normal (.object (ids.pick p.functionParent)),h)) ∧
  Last h calls i p.last

def Verified (strict : Bool) (p : Program) : Prop :=
  Matches p ∧ ∀ (S : Type) (h : Heap S) calls ids root i,
    Live h calls ids root i p.target → Executed strict h calls ids root i p

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  have m := matches_check ok
  refine ⟨m,?_⟩
  intro S h calls ids root i live
  obtain ⟨o,node,ext,parent,_⟩ := live.subject
  refine ⟨resolved strict live.paths,?_,?_,?_,last live m.2.2.2.2⟩
  · rw [m.2.1]
    exact IntrinsicIntegrity.Open.executed ⟨o,node,ext⟩ .extensible
  · intro r call
    rw [← m.2.2.1]
    exact display_run live r call
  · intro r
    rw [Lineage.object_agrees,m.2.2.2.1]
    exact Lineage.direct_iff.mpr ⟨o,node,by rw [parent]; rfl⟩

namespace Example
def parents : Parents := ⟨1,2⟩

def subject (s : Target) : Object :=
  let o : Object := {prototype := some (parents.pick s.callable)}
  match s with
  | .ctor _ => o.put (key "prototype") (.data (.object 3) false false false)
  | .method _ _ _ => o
  | _ => o.put Tagging.tagKey (.data s.tag false false true)

def box (k : String) (j : ObjectId) : Object :=
  ({prototype := some 1} : Object).put (key k) (.data (.object j) true false true)

def owner (j : ObjectId) : Object :=
  ({prototype := some 2} : Object).put (key "prototype") (.data (.object j) false false false)

def chain : Target → List Object
  | .now => [box "Now" 0]
  | .ctor x => [box x 0]
  | .method x false k => [box x 5,box k 0]
  | .method x true k => [box x 5,owner 6,box k 0]
  | .instanceProto x => [box x 5,owner 0]

def heap (s : Target) : Heap Unit :=
  ⟨[subject s,{}, {prototype := some 1}, {prototype := some 1}] ++ chain s,()⟩

def calls (s : Target) (i : ObjectId) : Bool :=
  if i == 0 then s.callable else i == 2 || i == 5

theorem paths (s : Target) : Paths (heap s) 4 0 s := by
  cases s with
  | now => exact .now ⟨box "Now" 0,rfl,Object.own_put _ _ _⟩
  | ctor x => exact .ctor ⟨box x 0,rfl,Object.own_put _ _ _⟩
  | instanceProto x =>
    exact .instanceProto (j := 5)
      ⟨box x 5,rfl,Object.own_put _ _ _⟩ ⟨owner 0,rfl,Object.own_put _ _ _⟩
  | method x b k =>
    cases b with
    | false =>
      exact .method (j := 5) ⟨box x 5,rfl,Object.own_put _ _ _⟩
        ⟨box k 0,rfl,Object.own_put _ _ _⟩
    | true =>
      exact .member (j := 5) (u := 6) ⟨box x 5,rfl,Object.own_put _ _ _⟩
        ⟨owner 6,rfl,Object.own_put _ _ _⟩ ⟨box k 0,rfl,Object.own_put _ _ _⟩

theorem live (s : Target) : Live (heap s) (calls s) parents 4 0 s := by
  refine ⟨paths s,⟨{},{prototype := some 1},rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    by decide,rfl,subject s,rfl,?_⟩
  cases s with
  | ctor _ => exact ⟨rfl,rfl,rfl,3,{prototype := some 1},rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl,rfl⟩

end Example

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ h : Heap Unit, ∃ calls ids root i,
      Live h calls ids root i p.target ∧ Executed strict h calls ids root i p :=
  ⟨_,_,_,_,_,Example.live _,ok.2 _ _ _ _ _ _ (Example.live _)⟩

end JsProof.Test262.TemporalBuiltin
