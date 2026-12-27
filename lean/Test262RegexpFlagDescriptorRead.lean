import Test262RegexpFlagDescriptorInput

/-! Standalone RegExp flag observations consume the entire script. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagDescriptor
abbrev lexAll := DataViewNumericScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := Parser.kinds false ts
  if let .word "var" :: .word name :: .gt :: .word "RegExp" :: .dot ::
      .word "prototype" :: .semi :: rest := xs then
    guard (Realm.scriptIdentifier name)
    let ((s,present),more) ← Parser.test name "hasOwnProperty" rest
    return ← Parser.remove name s present more <|> Parser.loop name s present more
  let (b,tail) ← RegexpFlagProperty.Parser.snapshot xs
  let (probes,[]) ← RegexpFlagProperty.Parser.probes b ts.length tail | none
  guard (!probes.isEmpty)
  return .descriptor b.site probes

end JsProof.Test262.RegexpFlagDescriptor
