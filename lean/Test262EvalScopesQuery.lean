import Test262EvalScopesFrame

/-!
The direct flag depends on both the resolved intrinsic and the identifier spelling. Even when the alias points to that same function it is indirect. This fragment only admits identifiers in a protected ASCII name grammar and no computed eval source text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)

inductive Route where
  | direct | alias | comma
  deriving DecidableEq, Lean.ToExpr

def Route.directCall : Route → Bool
  | .direct => true
  | _ => false

def Route.binding : Route → String
  | .alias => "_eval"
  | _ => "eval"

def Route.site (kind : Route) (caller : Bool) : Site := ⟨caller,kind.directCall⟩

def letters (name : String) : Bool :=
  match bytes name with
  | '_' :: '_' :: d :: tail =>
    (decide (48 ≤ d.toNat ∧ d.toNat < 58)) &&
      tail.all (fun c => c == '_' || decide (48 ≤ c.toNat ∧ c.toNat < 58))
  | _ => false

inductive Query where
  | receiver
  | identifier
  | compare (left : Text) (name : String)
  deriving Lean.ToExpr, DecidableEq

def expression : Tokens → Option Query
  | [⟨.word "this",_⟩,⟨.semi,_⟩] => some .receiver
  | [⟨.word "x",_⟩,⟨.semi,_⟩] => some .identifier
  | [⟨.str s,_⟩,⟨.same,_⟩,⟨.word name,_⟩] => do
    guard (letters name)
    pure (.compare s name)
  | _ => none

def decode (text : Text) : Option (EvalResult.Decoded Query) := do
  let ts ← AnnexConflict.rescan text
  let d := EvalStrictness.directive text
  let tail ← LexicalDynamic.skipDirective d ts
  pure (.body d (← expression tail))

def Recovered (text : Text) (d : Bool) (q : Query) :=
  ∃ ts tail, AnnexConflict.Recovered text ts ∧ d = EvalStrictness.directive text ∧
    LexicalDynamic.skipDirective d ts = some tail ∧ expression tail = some q

theorem decoded {text r} (ok : decode text = some r) :
    ∃ d q, r = .body d q ∧ Recovered text d q := by
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨tail,skip,ok⟩ := unpack ok
  obtain ⟨q,read,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,rfl,ts,tail,AnnexConflict.rescan_sound scan,rfl,skip,read⟩

def load (s : State) (strict : Bool) (name : String) : Option (V × State) := do
  let (_,v,h) ← lookupValue s strict name
  pure (v,{s with heap := h})

def Loaded (s : State) (strict : Bool) (name : String) (v : V) (t : State) :=
  ∃ owner h, Resolved s strict name owner v h ∧ t = {s with heap := h}

theorem load_iff {s strict name v t} :
    load s strict name = some (v,t) ↔ Loaded s strict name v t := by
  constructor
  · intro ok
    obtain ⟨⟨owner,av,h⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨owner,h,lookupValue_iff.mp ran,rfl⟩
  · rintro ⟨r,h,step,rfl⟩
    exact repack (lookupValue_iff.mpr step) rfl

def eval (strict : Bool) (q : Query) (s : State) : Option (V × State) := do
  match q with
  | .receiver => pure (s.receiver,s)
  | .identifier => load s strict "x"
  | .compare left name =>
    let (v,t) ← load s strict name
    pure (flag (GeneratorMeta.strict (.primitive (.text left)) v),t)

def evaluate (direct strict : Bool) (q : Query) (s : State) :
    Option (EvalResult.Completion × State) := do
  let (v,t) ← eval strict q (s.enter 6 direct)
  pure (.normal v,{s with heap := t.heap})

def engine : Engine Query State := ⟨decode,evaluate⟩

def invoke (s : State) (caller : Bool) (kind : Route) (text : Text) : Option (V × State) := do
  let (f,u) ← load s caller kind.binding
  guard (f = evaluator)
  let (.normal v,t) ← EvalResult.perform engine true (kind.site caller)
    (.primitive (.text text)) u | none
  pure (v,t)

structure Applied (s : State) (caller : Bool) (kind : Route) (text : Text)
    (v : V) (t : State) : Prop where
  entry : ∃ d q u z, Loaded s caller kind.binding evaluator u ∧
    decode text = some (.body d q) ∧ Recovered text d q ∧
    eval ((kind.site caller).strict d) q (u.enter 6 kind.directCall) = some (v,z) ∧
    t = {u with heap := z.heap}

theorem invoke_iff {s caller kind text v t} :
    invoke s caller kind text = some (v,t) ↔ Applied s caller kind text v t := by
  constructor
  · intro ok
    obtain ⟨⟨f,u⟩,called,rest⟩ := unpack ok
    obtain ⟨_,same,remaining⟩ := unpack rest
    have eq : f = evaluator := ScopeEval.allowed same
    subst f
    obtain ⟨⟨c,w⟩,ran,hit⟩ := unpack remaining
    unfold EvalResult.perform at ran
    obtain ⟨_,_,internal⟩ := unpack ran
    obtain ⟨r,parsed,executed⟩ := unpack internal
    obtain ⟨d,q,shape,source⟩ := decoded parsed
    subst r
    obtain ⟨⟨result,out⟩,inside,accepted⟩ := unpack executed
    obtain ⟨⟨value,z⟩,resultEq,returned⟩ := unpack inside
    cases returned
    cases accepted
    cases hit
    exact ⟨d,q,u,z,load_iff.mp called,parsed,source,resultEq,rfl⟩
  · rintro ⟨d,q,u,z,called,parsed,_,inside,rfl⟩
    have permission : guard (evaluator = evaluator) = some () := by simp [guard]
    have run : evaluate kind.directCall ((kind.site caller).strict d) q u =
        some (.normal v,{u with heap := z.heap}) := repack inside rfl
    exact repack (load_iff.mpr called) (repack permission
      (repack (EvalResult.completed (site := kind.site caller) (e := engine) parsed run) rfl))

theorem Applied.restored {s caller kind text v t} (ok : Applied s caller kind text v t) :
    t.chain = s.chain ∧ t.outer = s.outer ∧ t.receiver = s.receiver := by
  obtain ⟨d,q,u,z,⟨owner,h,_,rfl⟩,_,_,_,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl⟩

theorem receiver (s : State) (direct strict : Bool) :
    evaluate direct strict .receiver s =
      some (.normal (if direct then s.receiver else globalThis),s) := by
  cases direct <;> rfl

end JsProof.Test262.EvalScopes
