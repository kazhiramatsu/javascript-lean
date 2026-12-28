import Test262EvalForeignRead

/-!
Fresh foreign identities follow the existing EvalOtherRealm interning model. The local declaration shadows the name eval, yet its value differs from the current realm intrinsic. Only the non-direct path is admitted. Host permission to compile is required, and evaluation writes the foreign global object only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalForeign
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open FunctionNew.Read (Reader)
open AsyncFromSync (take textToken)
open EvalResult (Site Engine)
open EvalCells (Store root top localId localFrame inside readValue read_iff_value)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef fresh reference)
open AnnexProperty (allowed permit)

def allocated : Store :=
  let t := fresh.script.functions
  let h := (t.fresh .partialObject {}).2
  let h := (h.fresh .builtIn {}).2
  {fresh with script := {fresh.script with functions := h}}

def install (s : Store) (x : String) (v : V) (deletable : Bool) : Option Store := do
  let g ← LexicalDynamic.declare s.script.globals (key x) deletable
  let g ← LexicalDynamic.put g (key x) v
  pure {s with script := {s.script with globals := g}}

def installed (s : Store) (x : String) (v : V) (deletable : Bool) : Store :=
  {s with script := {s.script with globals := s.script.globals.put (key x) (.data v true true deletable)}}

theorem created {s : Store} {x} (missing : s.script.globals.own (key x) = none)
    (ext : s.script.globals.extensible = true) (v : V) (deletable : Bool) :
    ∃ t, install s x v deletable = some t ∧
      t.script.globals.own (key x) = some (.data v true true deletable) ∧
      ∀ k, k ≠ key x → t.script.globals.own k = s.script.globals.own k := by
  obtain ⟨g,new,defined,old⟩ := LexicalDynamic.declare_new missing ext deletable
  obtain ⟨h,put,same,rest⟩ := LexicalDynamic.assign_preserves defined v
  exact ⟨_,repack new (repack put rfl),same,fun k ne => (rest k ne).trans (old k ne)⟩

def launch (outer : Text) : Option Store := do
  let t ← install allocated "x" (text outer) false
  let u ← t.declare "result"
  let .object id ← readValue fresh top root "eval" | none
  guard (reference otherEvalRef = some (.other,id))
  pure (u.reserve localId "eval" (.object otherEvalRef))

def home (outer : Text) :=
  ((installed (installed allocated "x" (text outer) false) "result" .undef false).reserve
    localId "eval" (.object otherEvalRef))

def away (innerValue : Text) := installed fresh "x" (text innerValue) true

theorem launched (outer : Text) : launch outer = some (home outer) := by
  exact repack (show install allocated "x" (text outer) false =
      some (installed allocated "x" (text outer) false) from rfl)
    (repack (show (installed allocated "x" (text outer) false).declare "result" =
        some (installed (installed allocated "x" (text outer) false) "result" .undef false) from rfl)
      (repack EvalOtherRealm.fresh_pair.2.2.2.2.2.2.2 rfl))

def loading (s : Store) : Option Nat := do
  let .object f ← readValue s inside localFrame "eval" | none
  pure f

theorem localEval (outer : Text) :
    readValue (home outer) inside localFrame "eval" = some (.object otherEvalRef) ∧
    readValue (home outer) top root "eval" = some (.object evalId) ∧
    loading (home outer) = some otherEvalRef ∧ otherEvalRef ≠ evalId := by
  have l : readValue (home outer) inside localFrame "eval" = some (.object otherEvalRef) :=
    read_iff_value.mpr ⟨(home outer).heap,Env.resolve_iff.mp rfl,rfl⟩
  have g : readValue (home outer) top root "eval" = some (.object evalId) :=
    read_iff_value.mpr ⟨(home outer).heap,Env.resolve_iff.mp rfl,rfl⟩
  exact ⟨l,g,repack l rfl,EvalOtherRealm.imported.2.2.2⟩

def engine : Engine Text Store where
  parse s := do pure (.body false (← inner s))
  eval direct strict value s := do
    guard (!direct && !strict)
    let t ← install s "x" (text value) true
    pure (.empty,t)

def dispatch (s : Realms) (caller : Bool) (code : Text) : Option Realms := do
  let id ← loading s.home
  guard (id ≠ evalId)
  let (realm,k) ← reference id
  guard (k = evalId)
  let (.normal .undef,t) ← EvalResult.perform engine true ⟨caller,false⟩
    (text code) (s.atRealm realm) | none
  pure (s.write realm t)

end JsProof.Test262.EvalForeign
