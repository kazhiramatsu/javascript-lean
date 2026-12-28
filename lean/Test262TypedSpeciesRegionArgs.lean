import Test262TypedSpeciesRegionArgsRead

/-!
The standard invocation and an alternative invocation padded with
undefined have the same formal values. The pinned compareArray in
assert.js checks the length first. A mismatch terminates the callback
before its instanceof assertion and propagates through the factory loop.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesRegionArgs
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)

inductive Checks (xs ys : List V) (h : Memory) : Objects.Completion V → Prop where
  | pass : xs = ys → Instance h → Checks xs ys h (.normal .undef)
  | lengthError : xs.length ≠ ys.length → Checks xs ys h (.throwValue TypedSpecies.error)

def assertions (k : Element) (auto : Bool) (n : Nat) (extra : Bool) (out : Objects.Completion V) :=
  let args := observed extra (selected k auto n)
  Checks args (expected k auto n) (capture args stored) out

theorem ordinary (k : Element) (auto : Bool) (n : Nat) :
    assertions k auto n false (.normal .undef) :=
  .pass ((standard _).trans (arguments ..)) (instance_of _)

theorem fixed (k : Element) (n : Nat) :
    assertions k false n true (.normal .undef) :=
  .pass rfl (instance_of _)

theorem padded (k : Element) (n : Nat) :
    assertions k true n true (.throwValue TypedSpecies.error) :=
  .lengthError (show 3 ≠ 2 by decide)

theorem exclusive {xs ys : List V} {h : Memory} {r s : Objects.Completion V}
    (first : Checks xs ys h r) (second : Checks xs ys h s) : r = s := by
  cases first with
  | pass eq _ =>
    cases second with
    | pass => rfl
    | lengthError ne => exact False.elim (ne (congrArg List.length eq))
  | lengthError ne =>
    cases second with
    | pass eq _ => exact False.elim (ne (congrArg List.length eq))
    | lengthError => rfl

def alternative (f : Factory) : Objects.Completion V :=
  if tracks f then .throwValue TypedSpecies.error else .normal .undef

structure Verdict (p : Program) (k : Element) (f : Factory) : Prop where
  inputs : Requested p.source k f p.expectedLength
  standardCall : Created p.source k f p.expectedLength false
  passed : assertions k (tracks f) p.expectedLength false (.normal .undef)
  alternativeCall : Created p.source k f p.expectedLength true
  contrast : assertions k (tracks f) p.expectedLength true (alternative f)

def fixedPrefix (iter : Bool) : List Factory :=
  [.passthrough,.array,.arrayLike] ++ (if iter then [.iterable] else []) ++ [.buffer]

def Stopped (p : Program) (iter half le : Bool) :=
  TypedSpecies.Factories p.source (fun k f _ _ =>
    Verdict p k f ∧ alternative f = .normal .undef) half le (fixedPrefix iter) ∧
  ∃ k rest mem, p.source.family.elements half = k::rest ∧
    Prepared p.source.sample k .resizable le mem ∧ Verdict p k .resizable ∧
    alternative .resizable = .throwValue TypedSpecies.error

theorem stop_at_first {p : Program}
    (all : Complete p.source (fun k f _ _ => Verdict p k f) false) (iter half le : Bool) :
    Stopped p iter half le := by
  have runs := all ⟨iter,true,false⟩ (fun _ => rfl) half le
  change TypedSpecies.Factories _ _ _ _ (Features.mk iter true false).factories at runs
  have split : (Features.mk iter true false).factories =
      fixedPrefix iter ++ [.resizable,.grown,.shrunk] := by cases iter <;> rfl
  rw [split] at runs
  have plain : ∀ f ∈ fixedPrefix iter, alternative f = .normal .undef := by
    intro f mem
    cases iter
    · change f ∈ [Factory.passthrough,.array,.arrayLike,.buffer] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> rfl
    · change f ∈ [Factory.passthrough,.array,.arrayLike,.iterable,.buffer] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> rfl
  unfold Stopped
  generalize fixedPrefix iter = fs at runs plain ⊢
  induction fs with
  | nil =>
    cases runs with
    | next first =>
      cases eq : p.source.family.elements half with
      | nil => exact False.elim (p.source.family.nonempty _ eq)
      | cons k rest =>
        rw [eq] at first
        cases first with
        | next entry =>
          obtain ⟨mem,ready,steps⟩ := entry
          exact ⟨.nil,k,rest,mem,rfl,ready,steps,rfl⟩
  | cons f fs ih =>
    cases runs with
    | next head tail =>
      obtain ⟨before,stop⟩ := ih tail (fun _ m => plain _ (.tail _ m))
      refine ⟨.next (TypedArrayFamily.visits_iff.mpr ?_) before,stop⟩
      intro k m
      obtain ⟨mem,ready,steps⟩ := TypedArrayFamily.visits_iff.mp head k m
      exact ⟨mem,ready,steps,plain _ (.head _)⟩

def Passed (p : Program) :=
  Installed ∧ Complete p.source (fun k f _ _ => Verdict p k f) false ∧
    ∀ iter half le, Stopped p iter half le

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨valid,size⟩ := Bool.and_eq_true_iff.mp ok
  have all : Complete p.source (fun k f _ _ => Verdict p k f) false := by
    apply TypedSpeciesDefault.uniform valid
    intro k f le mem _ ready
    refine ⟨requested ready (of_decide_eq_true size),created ..,ordinary ..,created ..,?_⟩
    unfold alternative
    cases tracks f
    · exact fixed ..
    · exact padded ..
  exact ⟨installed,all,stop_at_first all⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedSpeciesRegionArgs
