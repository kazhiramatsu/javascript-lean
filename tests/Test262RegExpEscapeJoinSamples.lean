import Test262RegExpEscapeJoin
import Test262Reflexivity

/-! Small token-level controls for the proof composition only. The
source adapter supplies independent lexical and execution obligations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeParts.Samples

def tokensOf (ts : List Lex.Kind) : Lex.Tokens := ts.map fun t => ⟨t,0,false⟩

def saved : Block :=
  ⟨⟨"",0,0,tokensOf [.word "const",.word "holder",.gt,.word "String",.dot,
    .word "fromCharCode",.lp,.decimal 36,.rp,.semi]⟩,[.bind "holder" (.codes [36])],[]⟩

def usage (rest : List Lex.Kind) : Block :=
  ⟨⟨"",0,0,tokensOf ([.word "assert",.dot,.word "sameValue",.lp,.word "RegExp",.dot,
     .word "escape",.lp,.word "holder",.rp,.comma,.text [92,36],.rp] ++ rest)⟩,
    [.same (.ref "holder") (.literal [92,36])],[]⟩

def initialized := beginScope.advance saved.body

theorem exact_prefix : Prefix beginScope saved := ⟨by kernel_rfl,by kernel_rfl⟩

theorem exact_reference : Prefix initialized (usage [.semi]) :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem whole_input :
    RegExpEscape.parse (RegExpModifierParts.tokens ([saved,usage [.semi]].map Block.source)) =
      some (program [saved,usage [.semi]]) :=
  Parsed.whole (.next exact_prefix (.next exact_reference (.done rfl)))

theorem missing_semicolon (bad : Prefix initialized (usage [])) : False := by
  have mismatch := congrFun (congrFun bad.exact 0) [.semi]
  change some (usage []).body = none at mismatch
  cases mismatch

theorem lost_declaration (bad : Prefix beginScope (usage [.semi])) : False := by
  have mismatch := congrFun (congrFun bad.exact 0) []
  change none = some (usage [.semi]).body at mismatch
  cases mismatch

theorem no_assertion (bad : Parsed beginScope [saved]) : False := by
  have mismatch := bad.whole
  change none = some (program [saved]) at mismatch
  cases mismatch

end JsProof.Test262.RegExpEscapeParts.Samples

#print axioms JsProof.Test262.RegExpEscapeParts.Samples.exact_prefix
#print axioms JsProof.Test262.RegExpEscapeParts.Samples.exact_reference
#print axioms JsProof.Test262.RegExpEscapeParts.Samples.whole_input
#print axioms JsProof.Test262.RegExpEscapeParts.Samples.missing_semicolon
#print axioms JsProof.Test262.RegExpEscapeParts.Samples.lost_declaration
#print axioms JsProof.Test262.RegExpEscapeParts.Samples.no_assertion
