namespace Case0
open JsProof.Test262.RegExpPassage
open JsProof.Objects.RegExpPassage (Marker advance)
open RegExpNameParts (Spells)

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Proposal := regExpPassageSnapshot% "Case0.body"
def part (i : Nat) := (proposal.parts.drop i).headD ⟨"",[],{}⟩
def span (i : Nat) := (proposal.spans.drop i).headD ""
def parts := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13,part 14,part 15,part 16,part 17,part 18,part 19,part 20,part 21,part 22,part 23,part 24,part 25,part 26,part 27,part 28,part 29,part 30,part 31,part 32,part 33,part 34,part 35,part 36,part 37,part 38,part 39]
def ending := (part 39).next

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem inputName : introName proposal.introText = some proposal.name := by kernel_rfl
theorem scanned : RegExpScan.continuation 0 proposal.ending.utf8ByteSize proposal.ending =
    some proposal.tail := by kernel_rfl
theorem parsed : suffix proposal.name (proposal.tail.map Lex.Token.kind) = some proposal.plan :=
  by kernel_rfl
theorem readyToRun : enabled proposal.plan = true := by kernel_rfl

theorem text42 : Spells [proposal.introText,(part 0).raw] (span 0) :=
  Spells.pair (Spells.single proposal.introText) (Spells.single (part 0).raw) (by kernel_rfl)
theorem text43 : Spells [(part 2).raw,(part 3).raw] (span 1) :=
  Spells.pair (Spells.single (part 2).raw) (Spells.single (part 3).raw) (by kernel_rfl)
theorem text44 : Spells [(part 1).raw,(part 2).raw,(part 3).raw] (span 2) :=
  Spells.pair (Spells.single (part 1).raw) text43 (by kernel_rfl)
theorem text45 : Spells [proposal.introText,(part 0).raw,(part 1).raw,(part 2).raw,(part 3).raw] (span 3) :=
  Spells.pair text42 text44 (by kernel_rfl)
theorem text46 : Spells [(part 4).raw,(part 5).raw] (span 4) :=
  Spells.pair (Spells.single (part 4).raw) (Spells.single (part 5).raw) (by kernel_rfl)
theorem text47 : Spells [(part 7).raw,(part 8).raw] (span 5) :=
  Spells.pair (Spells.single (part 7).raw) (Spells.single (part 8).raw) (by kernel_rfl)
theorem text48 : Spells [(part 6).raw,(part 7).raw,(part 8).raw] (span 6) :=
  Spells.pair (Spells.single (part 6).raw) text47 (by kernel_rfl)
theorem text49 : Spells [(part 4).raw,(part 5).raw,(part 6).raw,(part 7).raw,(part 8).raw] (span 7) :=
  Spells.pair text46 text48 (by kernel_rfl)
theorem text50 : Spells [proposal.introText,(part 0).raw,(part 1).raw,(part 2).raw,(part 3).raw,(part 4).raw,(part 5).raw,(part 6).raw,(part 7).raw,(part 8).raw] (span 8) :=
  Spells.pair text45 text49 (by kernel_rfl)
theorem text51 : Spells [(part 9).raw,(part 10).raw] (span 9) :=
  Spells.pair (Spells.single (part 9).raw) (Spells.single (part 10).raw) (by kernel_rfl)
theorem text52 : Spells [(part 12).raw,(part 13).raw] (span 10) :=
  Spells.pair (Spells.single (part 12).raw) (Spells.single (part 13).raw) (by kernel_rfl)
theorem text53 : Spells [(part 11).raw,(part 12).raw,(part 13).raw] (span 11) :=
  Spells.pair (Spells.single (part 11).raw) text52 (by kernel_rfl)
theorem text54 : Spells [(part 9).raw,(part 10).raw,(part 11).raw,(part 12).raw,(part 13).raw] (span 12) :=
  Spells.pair text51 text53 (by kernel_rfl)
theorem text55 : Spells [(part 15).raw,(part 16).raw] (span 13) :=
  Spells.pair (Spells.single (part 15).raw) (Spells.single (part 16).raw) (by kernel_rfl)
theorem text56 : Spells [(part 14).raw,(part 15).raw,(part 16).raw] (span 14) :=
  Spells.pair (Spells.single (part 14).raw) text55 (by kernel_rfl)
theorem text57 : Spells [(part 18).raw,(part 19).raw] (span 15) :=
  Spells.pair (Spells.single (part 18).raw) (Spells.single (part 19).raw) (by kernel_rfl)
theorem text58 : Spells [(part 17).raw,(part 18).raw,(part 19).raw] (span 16) :=
  Spells.pair (Spells.single (part 17).raw) text57 (by kernel_rfl)
theorem text59 : Spells [(part 14).raw,(part 15).raw,(part 16).raw,(part 17).raw,(part 18).raw,(part 19).raw] (span 17) :=
  Spells.pair text56 text58 (by kernel_rfl)
theorem text60 : Spells [(part 9).raw,(part 10).raw,(part 11).raw,(part 12).raw,(part 13).raw,(part 14).raw,(part 15).raw,(part 16).raw,(part 17).raw,(part 18).raw,(part 19).raw] (span 18) :=
  Spells.pair text54 text59 (by kernel_rfl)
theorem text61 : Spells [proposal.introText,(part 0).raw,(part 1).raw,(part 2).raw,(part 3).raw,(part 4).raw,(part 5).raw,(part 6).raw,(part 7).raw,(part 8).raw,(part 9).raw,(part 10).raw,(part 11).raw,(part 12).raw,(part 13).raw,(part 14).raw,(part 15).raw,(part 16).raw,(part 17).raw,(part 18).raw,(part 19).raw] (span 19) :=
  Spells.pair text50 text60 (by kernel_rfl)
theorem text62 : Spells [(part 20).raw,(part 21).raw] (span 20) :=
  Spells.pair (Spells.single (part 20).raw) (Spells.single (part 21).raw) (by kernel_rfl)
theorem text63 : Spells [(part 23).raw,(part 24).raw] (span 21) :=
  Spells.pair (Spells.single (part 23).raw) (Spells.single (part 24).raw) (by kernel_rfl)
theorem text64 : Spells [(part 22).raw,(part 23).raw,(part 24).raw] (span 22) :=
  Spells.pair (Spells.single (part 22).raw) text63 (by kernel_rfl)
theorem text65 : Spells [(part 20).raw,(part 21).raw,(part 22).raw,(part 23).raw,(part 24).raw] (span 23) :=
  Spells.pair text62 text64 (by kernel_rfl)
theorem text66 : Spells [(part 25).raw,(part 26).raw] (span 24) :=
  Spells.pair (Spells.single (part 25).raw) (Spells.single (part 26).raw) (by kernel_rfl)
theorem text67 : Spells [(part 28).raw,(part 29).raw] (span 25) :=
  Spells.pair (Spells.single (part 28).raw) (Spells.single (part 29).raw) (by kernel_rfl)
theorem text68 : Spells [(part 27).raw,(part 28).raw,(part 29).raw] (span 26) :=
  Spells.pair (Spells.single (part 27).raw) text67 (by kernel_rfl)
theorem text69 : Spells [(part 25).raw,(part 26).raw,(part 27).raw,(part 28).raw,(part 29).raw] (span 27) :=
  Spells.pair text66 text68 (by kernel_rfl)
theorem text70 : Spells [(part 20).raw,(part 21).raw,(part 22).raw,(part 23).raw,(part 24).raw,(part 25).raw,(part 26).raw,(part 27).raw,(part 28).raw,(part 29).raw] (span 28) :=
  Spells.pair text65 text69 (by kernel_rfl)
theorem text71 : Spells [(part 30).raw,(part 31).raw] (span 29) :=
  Spells.pair (Spells.single (part 30).raw) (Spells.single (part 31).raw) (by kernel_rfl)
theorem text72 : Spells [(part 33).raw,(part 34).raw] (span 30) :=
  Spells.pair (Spells.single (part 33).raw) (Spells.single (part 34).raw) (by kernel_rfl)
theorem text73 : Spells [(part 32).raw,(part 33).raw,(part 34).raw] (span 31) :=
  Spells.pair (Spells.single (part 32).raw) text72 (by kernel_rfl)
theorem text74 : Spells [(part 30).raw,(part 31).raw,(part 32).raw,(part 33).raw,(part 34).raw] (span 32) :=
  Spells.pair text71 text73 (by kernel_rfl)
theorem text75 : Spells [(part 36).raw,(part 37).raw] (span 33) :=
  Spells.pair (Spells.single (part 36).raw) (Spells.single (part 37).raw) (by kernel_rfl)
theorem text76 : Spells [(part 35).raw,(part 36).raw,(part 37).raw] (span 34) :=
  Spells.pair (Spells.single (part 35).raw) text75 (by kernel_rfl)
theorem text77 : Spells [(part 39).raw,proposal.ending] (span 35) :=
  Spells.pair (Spells.single (part 39).raw) (Spells.single proposal.ending) (by kernel_rfl)
theorem text78 : Spells [(part 38).raw,(part 39).raw,proposal.ending] (span 36) :=
  Spells.pair (Spells.single (part 38).raw) text77 (by kernel_rfl)
theorem text79 : Spells [(part 35).raw,(part 36).raw,(part 37).raw,(part 38).raw,(part 39).raw,proposal.ending] (span 37) :=
  Spells.pair text76 text78 (by kernel_rfl)
theorem text80 : Spells [(part 30).raw,(part 31).raw,(part 32).raw,(part 33).raw,(part 34).raw,(part 35).raw,(part 36).raw,(part 37).raw,(part 38).raw,(part 39).raw,proposal.ending] (span 38) :=
  Spells.pair text74 text79 (by kernel_rfl)
theorem text81 : Spells [(part 20).raw,(part 21).raw,(part 22).raw,(part 23).raw,(part 24).raw,(part 25).raw,(part 26).raw,(part 27).raw,(part 28).raw,(part 29).raw,(part 30).raw,(part 31).raw,(part 32).raw,(part 33).raw,(part 34).raw,(part 35).raw,(part 36).raw,(part 37).raw,(part 38).raw,(part 39).raw,proposal.ending] (span 39) :=
  Spells.pair text70 text80 (by kernel_rfl)
theorem wholeText : Spells [proposal.introText,(part 0).raw,(part 1).raw,(part 2).raw,(part 3).raw,(part 4).raw,(part 5).raw,(part 6).raw,(part 7).raw,(part 8).raw,(part 9).raw,(part 10).raw,(part 11).raw,(part 12).raw,(part 13).raw,(part 14).raw,(part 15).raw,(part 16).raw,(part 17).raw,(part 18).raw,(part 19).raw,(part 20).raw,(part 21).raw,(part 22).raw,(part 23).raw,(part 24).raw,(part 25).raw,(part 26).raw,(part 27).raw,(part 28).raw,(part 29).raw,(part 30).raw,(part 31).raw,(part 32).raw,(part 33).raw,(part 34).raw,(part 35).raw,(part 36).raw,(part 37).raw,(part 38).raw,(part 39).raw,proposal.ending] body :=
  Spells.pair text61 text81 (by kernel_rfl)

theorem link0 : Link proposal.plan {} (part 0) (parts.drop 1) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link1 : Link proposal.plan (part 0).next (part 1) (parts.drop 2) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link2 : Link proposal.plan (part 1).next (part 2) (parts.drop 3) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link3 : Link proposal.plan (part 2).next (part 3) (parts.drop 4) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link4 : Link proposal.plan (part 3).next (part 4) (parts.drop 5) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link5 : Link proposal.plan (part 4).next (part 5) (parts.drop 6) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link6 : Link proposal.plan (part 5).next (part 6) (parts.drop 7) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link7 : Link proposal.plan (part 6).next (part 7) (parts.drop 8) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link8 : Link proposal.plan (part 7).next (part 8) (parts.drop 9) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link9 : Link proposal.plan (part 8).next (part 9) (parts.drop 10) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link10 : Link proposal.plan (part 9).next (part 10) (parts.drop 11) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link11 : Link proposal.plan (part 10).next (part 11) (parts.drop 12) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link12 : Link proposal.plan (part 11).next (part 12) (parts.drop 13) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link13 : Link proposal.plan (part 12).next (part 13) (parts.drop 14) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link14 : Link proposal.plan (part 13).next (part 14) (parts.drop 15) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link15 : Link proposal.plan (part 14).next (part 15) (parts.drop 16) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link16 : Link proposal.plan (part 15).next (part 16) (parts.drop 17) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link17 : Link proposal.plan (part 16).next (part 17) (parts.drop 18) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link18 : Link proposal.plan (part 17).next (part 18) (parts.drop 19) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link19 : Link proposal.plan (part 18).next (part 19) (parts.drop 20) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link20 : Link proposal.plan (part 19).next (part 20) (parts.drop 21) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link21 : Link proposal.plan (part 20).next (part 21) (parts.drop 22) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link22 : Link proposal.plan (part 21).next (part 22) (parts.drop 23) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link23 : Link proposal.plan (part 22).next (part 23) (parts.drop 24) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link24 : Link proposal.plan (part 23).next (part 24) (parts.drop 25) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link25 : Link proposal.plan (part 24).next (part 25) (parts.drop 26) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link26 : Link proposal.plan (part 25).next (part 26) (parts.drop 27) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link27 : Link proposal.plan (part 26).next (part 27) (parts.drop 28) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link28 : Link proposal.plan (part 27).next (part 28) (parts.drop 29) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link29 : Link proposal.plan (part 28).next (part 29) (parts.drop 30) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link30 : Link proposal.plan (part 29).next (part 30) (parts.drop 31) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link31 : Link proposal.plan (part 30).next (part 31) (parts.drop 32) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link32 : Link proposal.plan (part 31).next (part 32) (parts.drop 33) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link33 : Link proposal.plan (part 32).next (part 33) (parts.drop 34) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link34 : Link proposal.plan (part 33).next (part 34) (parts.drop 35) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link35 : Link proposal.plan (part 34).next (part 35) (parts.drop 36) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link36 : Link proposal.plan (part 35).next (part 36) (parts.drop 37) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link37 : Link proposal.plan (part 36).next (part 37) (parts.drop 38) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link38 : Link proposal.plan (part 37).next (part 38) (parts.drop 39) :=
  ⟨by kernel_rfl,by kernel_rfl⟩
theorem link39 : Link proposal.plan (part 38).next (part 39) (parts.drop 40) :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem chainProof : Chain proposal.plan {} parts ending := by
  refine .next link0 ?_
  refine .next link1 ?_
  refine .next link2 ?_
  refine .next link3 ?_
  refine .next link4 ?_
  refine .next link5 ?_
  refine .next link6 ?_
  refine .next link7 ?_
  refine .next link8 ?_
  refine .next link9 ?_
  refine .next link10 ?_
  refine .next link11 ?_
  refine .next link12 ?_
  refine .next link13 ?_
  refine .next link14 ?_
  refine .next link15 ?_
  refine .next link16 ?_
  refine .next link17 ?_
  refine .next link18 ?_
  refine .next link19 ?_
  refine .next link20 ?_
  refine .next link21 ?_
  refine .next link22 ?_
  refine .next link23 ?_
  refine .next link24 ?_
  refine .next link25 ?_
  refine .next link26 ?_
  refine .next link27 ?_
  refine .next link28 ?_
  refine .next link29 ?_
  refine .next link30 ?_
  refine .next link31 ?_
  refine .next link32 ?_
  refine .next link33 ?_
  refine .next link34 ?_
  refine .next link35 ?_
  refine .next link36 ?_
  refine .next link37 ?_
  refine .next link38 ?_
  refine .next link39 ?_
  exact .stop (by kernel_rfl)

theorem proved : ∀ strict, RegExpPassage.Pass strict (script strict raw) :=
  fun strict => RegExpPassage.pass_parts (strict := strict) (ps := parts)
    (first := proposal.introText) (last := proposal.ending) bind comment wholeText inputName
    scanned parsed (by kernel_rfl) readyToRun chainProof (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
