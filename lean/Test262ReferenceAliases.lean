import Test262ReferenceAliasesRead

/-!
Both scripts run in an ordinary initial realm with clean Array and String intrinsics. Every write is successful and bound. Strictness does not affect these branches. Repeated var declarations reuse their existing bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceAliases
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)

def comparison (h : World) (k : Key) (expected : V) : Option Bool := do
  let actual ← field h "itemsRef" k
  pure (!ObjectBox.strict actual expected)

def sameArray (h : World) : Option Bool := do
  ObjectBox.loose h (← ObjectBox.lookup h "items") (← ObjectBox.lookup h "itemsRef")

/-- Each test takes its normal continuation exactly when the actual
condition is false. The diagnostic arguments are then unobserved. -/
def Runs : Program → Prop
  | .mutate x v n y z expected =>
    prepare realm x = some (first x) ∧
    Objects.ArrayUpdate.Executes ops (first x) (request firstId (text v)) (.normal (num 4),grown x v) 2 ∧
    alias (grown x v) = some (kept x v) ∧
    comparison (kept x v) lengthKey (num n) = some false ∧
    prepare (kept x v) y = some (second x v y) ∧
    modify (second x v y) z = some (revised x v y z) ∧
    comparison (revised x v y z) (indexKey 1) (text expected) = some false
  | .replace x a b =>
    prepare realm x = some (first x) ∧
    Assigned (first x) [text a,text b] (replaced x a b) ∧
    sameArray (replaced x a b) = some false
  | .append suffix =>
    StringCase.prepare = some StringCase.shared ∧
    StringCase.assign StringCase.shared suffix = some (StringCase.after suffix) ∧
    StringCase.equal (StringCase.after suffix) = some (false,StringCase.after suffix)

def check : Program → Bool
  | .mutate _ _ n _ z e => ObjectBox.strict (num 4) (num n) && ObjectBox.strict (text z) (text e)
  | .replace .. => true
  | .append xs => !xs.isEmpty

theorem same {h k actual expected} (read : field h "itemsRef" k = some actual) :
    comparison h k expected = some false ↔ ObjectBox.strict actual expected = true := by
  rw [comparison,read]
  change some (!ObjectBox.strict actual expected) = some false ↔ _
  cases ObjectBox.strict actual expected <;> decide

theorem check_iff : check p = true ↔ Runs p := by
  cases p with
  | mutate x v n y z e =>
    obtain ⟨_,keep,_,size⟩ := appended x v
    obtain ⟨made,wrote,hit,_⟩ := updated x v y z
    rw [check,Bool.and_eq_true]
    constructor
    · rintro ⟨len,value⟩
      exact ⟨(prepared x).1,two_writes x v,keep,(same size).mpr len,made,wrote,(same hit).mpr value⟩
    · rintro ⟨_,_,_,len,_,_,value⟩
      exact ⟨(same size).mp len,(same hit).mp value⟩
  | replace x a b =>
    exact ⟨fun _ => ⟨(prepared x).1,(reassigned x a b).1,rfl⟩,fun _ => rfl⟩
  | append suffix =>
    cases suffix with
    | nil =>
      constructor
      · intro eq; cases eq
      · rintro ⟨_,_,no⟩
        rw [StringCase.empty] at no
        cases no
    | cons u us =>
      exact ⟨fun _ => ⟨StringCase.created.2.1,(StringCase.appended _).2.1,StringCase.different u us⟩,
        fun _ => rfl⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧ Runs p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ran⟩ := ok
  exact ⟨ts,p,tokens,parse_iff.mpr parsed,check_iff.mpr ran⟩

end JsProof.Test262.ReferenceAliases
