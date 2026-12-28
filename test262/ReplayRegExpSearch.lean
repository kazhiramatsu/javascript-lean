import ReplayBasis
import Test262RegExpTextReplace
import Test262RegExpTextMatch
import Test262RegExpTextSearch
import Test262RegExpStatementEval
import Test262RegExpStatement
import Test262RegExpGrid
import Test262RegExpLegacyNames
import Test262RegExpLegacyBehind
import Test262RegExpLegacyReuse
import Test262RegExpLegacyArray
import Test262RegExpLegacyParts
import Test262RegExpLegacyMatch
import Test262RegExpCompileSplit
import Test262RegExpCompileFlags
import Test262RegExpCompileProperties
import Test262RegExpCompileCoercion
import Test262RegExpCompileGuard
import Test262RegExpCompileAlias
import Test262RegExpRecompile
import Test262RegExpCompileTraits
import Test262RegExpText
import Test262RegExpNameEval
import Test262RegExpLink
import Test262RegExpCell
import Test262RegExpCodePoint
import Test262RegExpFactory
import Test262RegExpLastIndex
import Test262RegExpBirth
import Test262RegExpLine
import Test262RegExpFunction
import Test262RegExpQuoteUnicode
import Test262RegExpQuote
import Test262RegExpDetached
import Test262RegExpSequence
import Test262RegExpPatternReplace
import Test262RegExpOutput
import Test262RegExpBehind
import Test262RegExpWide
import Test262RegExpLexicalMatch
import Test262RegExpSetAlias
import Test262RegExpSetFold
import Test262RegExpSpaceLoop
import Test262RegExpSpace
import Test262RegExpNest
import Test262RegExpPunctuation
import Test262RegExpSweep

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpSweepSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSweep.lexAll body | throwError "unsupported token"
  let some ss := RegExpSweep.parse ts | throwError "unsupported RegExp character class iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPunctuationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpPunctuation.lexAll body | throwError "unsupported token"
  let some ss := RegExpPunctuation.parse ts | throwError "unsupported Constructed identity escapes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNestSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNest.lexAll body | throwError "unsupported token"
  let some ss := RegExpNest.parse ts | throwError "unsupported Dynamically nested RegExp groups script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSpaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSpace.lexAll body | throwError "unsupported token"
  let some ss := RegExpSpace.parse ts | throwError "unsupported UTF-16 whitespace replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSpaceLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSpaceLoop.lexAll body | throwError "unsupported token"
  let some ss := RegExpSpaceLoop.parse ts | throwError "unsupported Checked whitespace replacement loop script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSetFoldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSetFold.lexAll body | throwError "unsupported token"
  let some ss := RegExpSetFold.parse ts | throwError "unsupported Canonicalized Unicode sets script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSetAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSetAlias.lexAll body | throwError "unsupported token"
  let some ss := RegExpSetAlias.parse ts | throwError "unsupported Unicode property names and class characters script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLexicalMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLexicalMatch.lexAll body | throwError "unsupported token"
  let some ss := RegExpLexicalMatch.parse ts | throwError "unsupported Lexical matches and nullable repetitions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpWideSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpWide.lexAll body | throwError "unsupported token"
  let some ss := RegExpWide.parse ts | throwError "unsupported Quantifier bounds and string operands script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpBehindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpBehind.lexAll body | throwError "unsupported token"
  let some ss := RegExpBehind.parse ts | throwError "unsupported RegExp lookbehind capture order and slice boundaries script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpOutputSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpOutput.lexAll body | throwError "unsupported token"
  let some ss := RegExpOutput.parse ts | throwError "unsupported RegExp exec results script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPatternReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpPatternReplace.lexAll body | throwError "unsupported token"
  let some ss := RegExpPatternReplace.parse ts | throwError "unsupported RegExp replacement patterns script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSequenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSequence.lexAll body | throwError "unsupported token"
  let some ss := RegExpSequence.parse ts | throwError "unsupported RegExp string assignments script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpDetachedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpDetached.lexAll body | throwError "unsupported token"
  let some ss := RegExpDetached.parse ts | throwError "unsupported Detached RegExp.prototype.toString script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpQuoteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpQuote.lexAll body | throwError "unsupported token"
  let some ss := RegExpQuote.parse ts | throwError "unsupported RegExp source eval script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpQuoteUnicodeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpQuoteUnicode.lexAll body | throwError "unsupported token"
  let some ss := RegExpQuoteUnicode.parse ts | throwError "unsupported RegExp Unicode source eval script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFunctionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFunction.lexAll body | throwError "unsupported token"
  let some ss := RegExpFunction.parse body ts | throwError "unsupported RegExp declaration argument script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLineSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLine.lexAll body | throwError "unsupported token"
  let some ss := RegExpLine.parse ts | throwError "unsupported RegExp literal eval line terminator script"
  let (a,b) := (body,"")
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpBirthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpBirth.lexAll body | throwError "unsupported token"
  let some ss := RegExpBirth.parse ts | throwError "unsupported RegExp literal initialization script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLastIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLastIndex.lexAll body | throwError "unsupported token"
  let some ss := RegExpLastIndex.parse ts | throwError "unsupported RegExp lastIndex descriptor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFactorySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFactory.lexAll body | throwError "unsupported token"
  let some ss := RegExpFactory.parse ts | throwError "unsupported RegExp factory script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCodePointSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCodePoint.lexAll body | throwError "unsupported token"
  let some ss := RegExpCodePoint.parse ts | throwError "unsupported Unicode character values script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCellSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCell.lexAll body | throwError "unsupported token"
  let some ss := RegExpCell.parse ts | throwError "unsupported Mixed RegExp calls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLinkSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLink.lexAll body | throwError "unsupported token"
  let some ss := RegExpLink.parse ts | throwError "unsupported Resolved RegExp references script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNameEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNameEval.lexAll body | throwError "unsupported token"
  let some ss := RegExpNameEval.parse ts | throwError "unsupported Named evaluation failures script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpTextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpText.lexAll body | throwError "unsupported token"
  let some ss := RegExpText.parse ts | throwError "unsupported Unicode String and RegExp script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompileTraitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompileTraits.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompileTraits.parse ts | throwError "unsupported Annex B RegExp.prototype.compile attributes script"
  return Lean.toExpr (ts,ss)

elab "regExpRecompileSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpRecompile.lexAll body | throwError "unsupported token"
  let some ss := RegExpRecompile.parse ts | throwError "unsupported Annex B RegExp.prototype.compile script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompileAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompileAlias.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompileAlias.parse ts | throwError "unsupported Annex B RegExp.prototype.compile aliases script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompileGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompileGuard.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompileGuard.parse ts | throwError "unsupported Annex B RegExp.prototype.compile guards script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompileCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompileCoercion.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompileCoercion.parse ts | throwError "unsupported Annex B RegExp.prototype.compile coercion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompilePropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompileProperties.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompileProperties.parse ts | throwError "unsupported Annex B RegExp.prototype.compile property access script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompileFlagsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompileFlags.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompileFlags.parse ts | throwError "unsupported RegExp compile flag order script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompileSplitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompileSplit.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompileSplit.parse ts | throwError "unsupported RegExp compile during symbolic split script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLegacyMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLegacyMatch.lexAll body | throwError "unsupported token"
  let some ss := RegExpLegacyMatch.parse ts | throwError "unsupported Annex B regexp escapes and ranges script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLegacyPartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 400 && (pending.endsWith ";" || pending.endsWith ";\r") then
      chunks := chunks.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 16 then throwError "too many legacy segments"
  let mut offset := 0
  let mut pieces : Array RegExpModifierParts.Slice := #[]
  for i in [:16] do
    let s := chunks[i]?.getD ""
    let width := s.utf8ByteSize
    let some ts := RegExpModifierParts.scanAt offset width s |
      throwError "unsupported RegExp legacy token"
    pieces := pieces.push ⟨s,offset,width,ts⟩
    offset := offset + width
  let some program := RegExpLegacyMatch.parse (RegExpModifierParts.tokens pieces.toList) |
    throwError "unsupported RegExp legacy script"
  let block := RegExpLegacyParts.size
  if program.rows.length > 12 * block then throwError "too many legacy calls"
  let some rootFrame := RegExpLegacyMatch.start program.name |
    throwError "invalid legacy regexp declaration"
  let mut cursor := rootFrame
  let mut deltas : Array RegExpLegacyParts.Delta := #[]
  for j in [:12] do
    let rows := (program.rows.drop (j*block)).take block
    let some next := RegExpLegacyMatch.run program.name cursor rows |
      throwError "failed legacy regexp observation"
    deltas := deltas.push ⟨next.heap.nodes.drop cursor.heap.nodes.length,next.prior⟩
    cursor := next
  return Lean.toExpr (pieces.toList,program,deltas.toList)

elab "regExpLegacyArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLegacyArray.lexAll body | throwError "unsupported token"
  let some ss := RegExpLegacyArray.parse ts | throwError "unsupported Annex B regexp capture arrays script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLegacyReuseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLegacyReuse.lexAll body | throwError "unsupported token"
  let some ss := RegExpLegacyReuse.parse ts | throwError "unsupported repeated legacy regexp tests script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLegacyBehindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLegacyBehind.lexAll body | throwError "unsupported token"
  let some ss := RegExpLegacyBehind.parse ts | throwError "unsupported Legacy escapes in fixed-word lookbehind script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLegacyNamesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLegacyNames.lexAll body | throwError "unsupported token"
  let some ss := RegExpLegacyNames.parse ts | throwError "unsupported Legacy named-capture resolution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGridSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGrid.lexAll body | throwError "unsupported token"
  let some ss := RegExpGrid.parse ts | throwError "unsupported RegExp table iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpStatementSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpStatement.lexAll body | throwError "unsupported token"
  let some ss := RegExpStatement.parse ts | throwError "unsupported RegExp statement completion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpStatementEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpStatementEval.lexAll body | throwError "unsupported token"
  let some ss := RegExpStatementEval.parse ts | throwError "unsupported RegExp direct eval completion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpTextSearchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTextSearch.lexAll body | throwError "unsupported token"
  let some ss := RegExpTextSearch.parse ts | throwError "unsupported Unicode RegExp search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpTextScan.first a,RegExpTextScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpTextMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTextMatch.lexAll body | throwError "unsupported token"
  let some ss := RegExpTextMatch.parse ts | throwError "unsupported Unicode RegExp match script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpTextScan.first a,RegExpTextScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpTextReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTextReplace.lexAll body | throwError "unsupported token"
  let some ss := RegExpTextReplace.parse ts | throwError "unsupported Unicode RegExp replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpTextScan.first a,RegExpTextScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
