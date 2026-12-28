import Test262RelationCodeStrings

/-!
The lexical distinction between || and && is preserved. The only admitted disjunction tests two possible failures and skips the second field read if the first check fails. A trailing var declaration with no initializer keeps the previous statement completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationCode
open Values (Text Datum Number)
open RelationOrder (Statement Operator Binary Body Term Atom Store V key units read write)

namespace Read
open ComputedReserved.Read (take)
open RelationOrder.Read (string boolean failure notEqual localId word literal)

def evalProbe (ts : Tokens) : Option (Probe × Tokens) := do
  let (source,t) ← string (← take [.word "if",.lp,.word "eval",.lp] ts)
  let (expected,t) ← boolean (← notEqual (← take [.rp] t))
  let t ← failure (← take [.rp,.lc] t)
  pure (⟨source,expected⟩,← take [.rc] t)

def repeated : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← evalProbe t
    pure (p::(← repeated n t))

def creation : Tokens → Option (Creation × Tokens)
  | .standard ⟨.word "new",_⟩::t => do
    pure (.construct,← take [.word "Function",.semi] t)
  | ts => do
    let t ← take [.word "Function",.lp] ts
    match t with
    | .standard ⟨.rp,_⟩::t => pure (.call [],← take [.semi] t)
    | _ => do
      let (first,t) ← string t
      match t with
      | .standard ⟨.comma,_⟩::t => do
        let (second,t) ← string t
        pure (.call [first,second],← take [.rp,.semi] t)
      | _ => pure (.call [first],← take [.rp,.semi] t)

def declare (fn : String) (ts : Tokens) : Option (Op × Tokens) := do
  let (id,t) ← localId (← take [.word "var"] ts)
  guard (id ≠ fn)
  let t ← take [.semi] t
  match t with
  | .standard ⟨.word n,_⟩::.standard ⟨.eq,_⟩::t =>
    guard (id = n)
    let (v,t) ← RelationOrder.Read.atom t
    guard (v = .fresh none ∨ v = .construct fn)
    pure (.base (.declare id (some v)),← take [.semi] t)
  | _ => pure (.base (.declare id none),t)

def both (fn : String) (ts : Tokens) : Option (Op × Tokens) := do
  let (id,t) ← localId (← take [.word "if",.lp,.lp] ts)
  guard (id ≠ fn)
  let t ← notEqual (← take [.dot,.word "constructor"] t)
  let t ← take [.word fn,.rp,.both,.lp,.word id,.dot,.word "name"] t
  let (expected,t) ← string (← notEqual t)
  let t ← failure (← take [.rp,.rp,.lc] t)
  pure (.both id expected,← take [.rc] t)

def change (fn : String) (ts : Tokens) : Option (Op × Tokens) := do
  let t ← take [.word fn,.dot,.word "prototype"] ts
  match t with
  | .standard ⟨.dot,_⟩::t => do
    let (field,t) ← word t
    guard (field = "name" ∨ field = "type")
    let (v,t) ← literal (← take [.eq] t)
    pure (.edit (.property field v),← take [.semi] t)
  | .standard ⟨.eq,_⟩::.standard ⟨.word "Object",_⟩::t => do
    pure (.edit .inheritObject,← take [.dot,.word "prototype",.semi] t)
  | _ => do
    let (v,t) ← literal (← take [.eq] t)
    pure (.edit (.set v),← take [.semi] t)

def inert : Binary → Bool
  | ⟨.atom _,.instanceOf,.atom _⟩ => true
  | _ => false

def existing (ts : Tokens) : Option (Op × Tokens) := do
  let (s,t) ← RelationOrder.Read.conditional ts <|> RelationOrder.Read.attempt ts
  match s with
  | .test (.expect b _) | .attempt b (.error _) => guard (inert b)
  | .test (.value _ "constructor" (.name _)) => pure ()
  | _ => none
  pure (.base s,t)

def step (fn : String) (ts : Tokens) : Option (Op × Tokens) :=
  match ts with
  | .standard ⟨.word "var",_⟩::_ => declare fn ts
  | .standard ⟨.word "if",_⟩::_ => existing ts <|> both fn ts
  | .standard ⟨.word "try",_⟩::_ => existing ts
  | _ => change fn ts

def steps (fn : String) : Nat → Tokens → Option (List Op)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (op,t) ← step fn t
    pure (op::(← steps fn n t))

def endsWithCheck : List Op → Bool
  | .base (.declare _ none)::xs => endsWithCheck xs
  | .base (.attempt ..)::_ | .base (.test _)::_ | .both ..::_ => true
  | _ => false

def factory (ts : Tokens) : Option Factory := do
  let (id,t) ← localId (← take [.word "var"] ts)
  let t ← take [.eq] t <|> take [.semi,.word id,.eq] t
  let (how,t) ← creation t
  let commands ← steps id 15 t
  guard (endsWithCheck commands.reverse)
  pure ⟨id,how,commands⟩

end Read

def parse : Tokens → Option Program
  | [] => none
  | .standard ⟨.word "if",line⟩::t => do
    pure (.direct (← Read.repeated 16 (.standard ⟨.word "if",line⟩::t)))
  | ts => do pure (.factory (← Read.factory ts))

end JsProof.Test262.RelationCode
