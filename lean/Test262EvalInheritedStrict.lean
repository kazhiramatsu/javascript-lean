import Test262EvalStrictness

/-!
The two recognized strict early errors are a restricted identifier and a with statement. Their source tokens are checked in full before creating a syntax failure. A strict caller contributes to strictness only for direct calls. Other syntactic forms and unmatched tokens have no transition here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalInherited
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack poisonCall hidden fn link)
open Objects (Object Descriptor)
open FunctionNew.Read (Reader)
open AsyncFromSync (take textToken numberToken)
open EvalResult (Site Engine)
open EvalStrictness (Increment Before unresolvable inherited throwMissing reference)

abbrev LocalStore := AnnexEval.State
abbrev Tokens := Runtime.Tokens

def syntaxCtor := 13
def syntaxProto := 14
def syntaxPrototype : Object :=
  {properties := [hidden "constructor" (.object syntaxCtor) true]}
def initial : LocalStore :=
  let (_,h) := EvalStrictness.realm.fresh .ctor (fn 1 "SyntaxError" 1 [link syntaxProto false])
  let (_,h) := h.fresh .plain syntaxPrototype
  {functions := h}

def fault (s : LocalStore) : V × LocalStore :=
  let (id,t) := s.functions.fresh .plain {prototype := some syntaxProto}
  (.object id,{s with functions := t})

theorem freshFault (s : LocalStore) :
    (fault s).2.globals = s.globals ∧
    ∃ i, (fault s).1 = .object i ∧ s.functions.heap.node i = none ∧
      (fault s).2.functions.heap.node i = some {prototype := some syntaxProto} ∧
      ∀ k v, s.functions.heap.node k = some v → (fault s).2.functions.heap.node k = some v :=
  ⟨rfl,_,rfl,Objects.Heap.allocate_fresh _ {prototype := some syntaxProto},
    Objects.Heap.node_allocate _ {prototype := some syntaxProto},
    fun _ _ prior => Objects.Heap.allocate_preserves prior {prototype := some syntaxProto}⟩

theorem inherited_syntax {s : LocalStore}
    (prototype : s.functions.heap.node syntaxProto = some syntaxPrototype) :
    inherited (fault s).1 (fault s).2 = some (.object syntaxCtor) := by
  obtain ⟨i,id,_,here,keep⟩ := (freshFault s).2
  have read : Objects.Get poisonCall (fault s).2.functions.heap i (key "constructor") (.object i) 2
      (.normal (.object syntaxCtor),(fault s).2.functions.heap) :=
    ⟨_,.parent here rfl rfl (.own (keep _ _ prototype) rfl),.data⟩
  rw [id]
  exact repack (Objects.get_iff.mp read) rfl

inductive Rejection where
  | reserved | objectEnv
  deriving DecidableEq, Lean.ToExpr

def readEarly : Tokens → Option Rejection
  | [⟨.word "var",_⟩,⟨.word "static",_⟩,⟨.semi,_⟩] => some .reserved
  | [⟨.word "with",_⟩,⟨.lp,_⟩,⟨.lc,_⟩,⟨.rc,_⟩,⟨.rp,_⟩,⟨.lc,_⟩,⟨.rc,_⟩] => some .objectEnv
  | _ => none

def diagnose (text : Text) : Option Rejection := do
  readEarly (← AnnexConflict.rescan text)

def Evidence (text : Text) (why : Rejection) :=
  ∃ ts, AnnexConflict.Recovered text ts ∧ readEarly ts = some why

theorem evidence {text why} (read : diagnose text = some why) : Evidence text why := by
  obtain ⟨ts,raw,form⟩ := unpack read
  exact ⟨ts,AnnexConflict.rescan_sound raw,form⟩

def parser (site : Site) : Engine Unit LocalStore where
  parse text := do
    guard (site.strict false)
    let _ ← diagnose text
    pure .syntaxError
  eval _ _ _ _ := none

def failEarly (site : Site) (text : Text) (s : LocalStore) : Option (V × LocalStore) := do
  let (.syntaxError,t) ← EvalResult.perform (parser site) true site (.primitive (.text text)) s | none
  pure (fault t)

theorem failEarly_iff {site text s out} :
    failEarly site text s = some out ↔
      site.strict false = true ∧ (∃ why, diagnose text = some why) ∧ out = fault s := by
  constructor
  · intro yes
    unfold failEarly EvalResult.perform at yes
    obtain ⟨⟨c,t⟩,got,yes⟩ := unpack yes
    obtain ⟨_,_,got⟩ := unpack got
    obtain ⟨unit,read,got⟩ := unpack got
    obtain ⟨_,strict,rest⟩ := unpack read
    obtain ⟨why,whyEq,done⟩ := unpack rest
    cases done
    cases got
    cases yes
    exact ⟨GeneratorMeta.guarded strict,⟨why,whyEq⟩,rfl⟩
  · rintro ⟨strict,⟨why,h⟩,rfl⟩
    have parsed : (parser site).parse text = some .syntaxError := by
      exact repack (show guard (site.strict false) = some () by rw [strict]; rfl) (repack h rfl)
    exact repack (EvalResult.parsesInvalid site s parsed) rfl

theorem indirect_no_early (caller : Bool) (text : Text) (s : LocalStore) :
    failEarly ⟨caller,false⟩ text s = none := rfl

end JsProof.Test262.EvalInherited
