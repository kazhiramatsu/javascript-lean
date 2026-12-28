import Test262EvalCellsRun

/-!
A non-strict direct call made by an ordinary function reaches the caller's mutable frame. The assignment to initial reads the actual pre-body declaration. Mutation and deletion retain that original global reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalCells
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)

def evaluate (direct strict : Bool) (b : Body) (input : ReturnState) :
    Option (EvalResult.Completion × ReturnState) := do
  let s := input.store
  guard (gate true direct strict s b.name b.decl.body = .ready .caller)
  let t ← instantiate .caller s b.name b.decl.body
  let v ← readValue t active localFrame b.name
  let u ← t.publish "initial" v
  let (value,out) ← finish b v u
  guard (out.store.script.globals.own (key "initial") = some (.data v true true false))
  pure (.normal value,out)

def engine : Engine Body ReturnState := ⟨decode,evaluate⟩

structure Trace (b : Body) (s t u : Store) (initial result : V) (out : ReturnState) : Prop where
  dest : gate true true false s b.name b.decl.body = .ready .caller
  introduced : instantiate .caller s b.name b.decl.body = some t
  first : readValue t active localFrame b.name = some initial
  saved : t.publish "initial" initial = some u
  changed : finish b initial u = some (result,out)
  retained : out.store.script.globals.own (key "initial") = some (.data initial true true false)

theorem evaluate_iff {b s completion out} :
    evaluate true false b ⟨s,none⟩ = some (completion,out) ↔
      ∃ t u initial v, completion = .normal v ∧ Trace b s t u initial v out := by
  constructor
  · intro ok
    obtain ⟨_,ready,ok⟩ := unpack ok
    obtain ⟨t,introduced,ok⟩ := unpack ok
    obtain ⟨a,first,ok⟩ := unpack ok
    obtain ⟨u,saved,ok⟩ := unpack ok
    obtain ⟨⟨v,_⟩,changed,ok⟩ := unpack ok
    obtain ⟨_,retained,ok⟩ := unpack ok
    cases ok
    exact ⟨t,u,a,v,rfl,allowed ready,introduced,first,saved,changed,allowed retained⟩
  · rintro ⟨t,u,a,v,rfl,w⟩
    exact repack (permit w.dest) (repack w.introduced (repack w.first
      (repack w.saved (repack w.changed (repack (permit w.retained) rfl)))))

theorem Trace.deletion {b s t u initial result out} (ok : Trace b s t u initial result out)
    (d : b.change = .deletion) :
    ∃ c, out.escaped = some c ∧ c.chain = active ∧ c.name = b.name ∧ result = .object c.id ∧
      fetch ⟨localId,b.name⟩ out.store.memory = none ∧
      ∀ k, k ≠ ⟨localId,b.name⟩ → fetch k out.store.memory = fetch k u.memory := by
  have effect := ok.changed
  rw [finish,d] at effect
  exact delete_capture effect

theorem Trace.mutation {b s t u initial result out n} (ok : Trace b s t u initial result out)
    (d : b.change = .overwrite n) :
    result = num n ∧ out.escaped = none ∧
      ∃ flag, fetch ⟨localId,b.name⟩ out.store.memory = some ⟨result,flag⟩ := by
  have effect := ok.changed
  rw [finish,d] at effect
  exact assigned_value effect

theorem Trace.function_identity {n change s t u v result out}
    (ok : Trace ⟨.functionF n,change⟩ s t u v result out) :
    v = (function s "f" (.constant n)).1 := by
  have hit := frame_value ok.first
  have eq : (function s "f" (.constant n)).2.bind localId "f"
      (some (function s "f" (.constant n)).1) = t :=
    Option.some.inj ok.introduced
  rw [← eq] at hit
  change (fetch ⟨localId,"f"⟩ (install ⟨localId,"f"⟩
    (some (function s "f" (.constant n)).1) s.memory)).map Cell.value = some v at hit
  rw [install] at hit
  cases h : fetch ⟨localId,"f"⟩ s.memory <;> rw [h] at hit
  · rw [updated] at hit
    exact (Option.some.inj hit).symm
  · change (fetch _ (put _ _ _)).map Cell.value = _ at hit
    rw [updated] at hit
    exact (Option.some.inj hit).symm

theorem Trace.variable_identity {change s t u v result out}
    (ok : Trace ⟨.variableX,change⟩ s t u v result out) :
    v = ((fetch ⟨localId,"x"⟩ s.memory).map Cell.value).getD .undef := by
  have hit := frame_value ok.first
  have eq : s.bind localId "x" none = t := Option.some.inj ok.introduced
  rw [← eq] at hit
  change (fetch ⟨localId,"x"⟩ (install ⟨localId,"x"⟩ none s.memory)).map Cell.value = some v at hit
  cases h : fetch ⟨localId,"x"⟩ s.memory with
  | none =>
    rw [install,h] at hit
    rw [updated] at hit
    exact (Option.some.inj hit).symm
  | some c =>
    rw [prior_var h,h] at hit
    exact (Option.some.inj hit).symm

end JsProof.Test262.EvalCells
