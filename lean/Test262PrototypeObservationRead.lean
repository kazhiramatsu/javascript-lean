import Test262PrototypeObservationRun

/-! A closed Script with a data/accessor definition on a supported
prototype. Only fresh, rigid keys may be read, enumerated or written.
An identifier alias never rewrites a quoted property name. The scope
guard rejects binding a namespace or using any synthetic property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeObservation
open DescriptorScripts (Statement localName)
open DescriptorScripts.Parser (Tokens Reader)
open DescriptorView (Family)
abbrev lexAll := SearchScripts.lexAll

def free : Lex.Kind → Bool
  | .word s => !internalName s
  | _ => true

def rename : Lex.Kind → Lex.Kind
  | .word "Math" => .word math
  | .word "JSON" => .word json
  | .word "verifyEnumerable" => .word flag
  | t => t

theorem quoted (s : Values.Text) : rename (.text s) = .text s := rfl

def objectOf : String → Option String
  | "Boolean" => some Family.boolean.target
  | "RegExp" => some Family.regexp.target
  | "Function" => some DescriptorReceiver.functionTarget
  | "Object" => some Family.object.target
  | _ => none

def special : Reader Item
  | .word "var" :: .word x :: .gt :: .word "function" :: .lp :: .rp ::
    .lc :: .rc :: .semi :: ts => do
      guard (localName x)
      let decl := Statement.declare x (some (.instance DescriptorReceiver.functionSource))
      return (.regular decl,ts)
  | .word "var" :: .word x :: .gt :: .word f :: .dot :: .word "bind" ::
    .lp :: .lc :: .rc :: .rp :: .semi :: ts => do
      guard (localName x && localName f)
      return (.bound x f,ts)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word ctor ::
    .dot :: .word "prototype" :: .comma :: .text n :: .comma :: ts => do
      let parent ← objectOf ctor
      let (attrs,.rp :: .semi :: tail) ← DescriptorScripts.Parser.expr ts | none
      let define := DescriptorScripts.Expr.apply (.define false) (.name parent)
        (DescriptorScripts.string n) attrs
      return (.regular (.act (.evaluate define)),tail)
  | _ => none

def regular (ts : Tokens) : Option (Item × Tokens) := do
  let (s,tail) ← DescriptorView.statement ts
  return (.regular s,tail)

def sequence : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | 0,_ => none
  | k+1,.semi :: ts => sequence k ts
  | k+1,ts => do
    let (x,rest) ← special ts <|> regular ts
    return x :: (← sequence k rest)

def parse (tokens : Lex.Tokens) : Option (List Item) := do
  guard (DescriptorScripts.contiguous tokens)
  let ts := tokens.map Lex.Token.kind
  guard (ts.all free)
  let p ← sequence tokens.length (ts.map rename)
  guard (safe p)
  return p

theorem accepted_scope (ok : parse tokens = some p) :
    DescriptorScripts.contiguous tokens = true ∧
    (tokens.map Lex.Token.kind).all free = true ∧ safe p = true := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨names,rest⟩ := DescriptorScripts.guard_then.mp more
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  exact ⟨boundary,names,valid⟩

end JsProof.Test262.PrototypeObservation
