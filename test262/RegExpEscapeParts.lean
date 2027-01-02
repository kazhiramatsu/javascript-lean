namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def snapshot : List RegExpEscapeParts.Block × List String := regExpEscapePartsSnapshot% "Case0.body"
def proposal := snapshot.1
def span (i : Nat) := (snapshot.2.drop i).headD ""
def part (n : Nat) := (proposal.drop n).headD ⟨⟨"",0,0,[]⟩,[],[]⟩
def env0 : RegExpEscape.Env := []

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem valid0 : (part 0).Valid env0 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env1 := (part 0).next env0
theorem valid1 : (part 1).Valid env1 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env2 := (part 1).next env1
theorem valid2 : (part 2).Valid env2 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env3 := (part 2).next env2
theorem valid3 : (part 3).Valid env3 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env4 := (part 3).next env3
theorem valid4 : (part 4).Valid env4 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env5 := (part 4).next env4
theorem valid5 : (part 5).Valid env5 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env6 := (part 5).next env5
theorem valid6 : (part 6).Valid env6 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env7 := (part 6).next env6
theorem valid7 : (part 7).Valid env7 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env8 := (part 7).next env7
theorem valid8 : (part 8).Valid env8 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env9 := (part 8).next env8
theorem valid9 : (part 9).Valid env9 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env10 := (part 9).next env9
theorem valid10 : (part 10).Valid env10 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env11 := (part 10).next env10
theorem valid11 : (part 11).Valid env11 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env12 := (part 11).next env11
theorem valid12 : (part 12).Valid env12 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env13 := (part 12).next env12
theorem valid13 : (part 13).Valid env13 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env14 := (part 13).next env13
theorem valid14 : (part 14).Valid env14 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env15 := (part 14).next env14
theorem valid15 : (part 15).Valid env15 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env16 := (part 15).next env15
theorem valid16 : (part 16).Valid env16 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env17 := (part 16).next env16
theorem valid17 : (part 17).Valid env17 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env18 := (part 17).next env17
theorem valid18 : (part 18).Valid env18 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env19 := (part 18).next env18
theorem valid19 : (part 19).Valid env19 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env20 := (part 19).next env19
theorem valid20 : (part 20).Valid env20 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env21 := (part 20).next env20
theorem valid21 : (part 21).Valid env21 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env22 := (part 21).next env21
theorem valid22 : (part 22).Valid env22 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env23 := (part 22).next env22
theorem valid23 : (part 23).Valid env23 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env24 := (part 23).next env23
theorem valid24 : (part 24).Valid env24 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env25 := (part 24).next env24
theorem valid25 : (part 25).Valid env25 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env26 := (part 25).next env25
theorem valid26 : (part 26).Valid env26 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env27 := (part 26).next env26
theorem valid27 : (part 27).Valid env27 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def pieces := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13,part 14,part 15,part 16,part 17,part 18,part 19,part 20,part 21,part 22,part 23,part 24,part 25,part 26,part 27]
theorem chain : RegExpEscapeParts.Chain 0 [] pieces := by
  refine .next (by kernel_rfl) valid0 ?_
  refine .next (by kernel_rfl) valid1 ?_
  refine .next (by kernel_rfl) valid2 ?_
  refine .next (by kernel_rfl) valid3 ?_
  refine .next (by kernel_rfl) valid4 ?_
  refine .next (by kernel_rfl) valid5 ?_
  refine .next (by kernel_rfl) valid6 ?_
  refine .next (by kernel_rfl) valid7 ?_
  refine .next (by kernel_rfl) valid8 ?_
  refine .next (by kernel_rfl) valid9 ?_
  refine .next (by kernel_rfl) valid10 ?_
  refine .next (by kernel_rfl) valid11 ?_
  refine .next (by kernel_rfl) valid12 ?_
  refine .next (by kernel_rfl) valid13 ?_
  refine .next (by kernel_rfl) valid14 ?_
  refine .next (by kernel_rfl) valid15 ?_
  refine .next (by kernel_rfl) valid16 ?_
  refine .next (by kernel_rfl) valid17 ?_
  refine .next (by kernel_rfl) valid18 ?_
  refine .next (by kernel_rfl) valid19 ?_
  refine .next (by kernel_rfl) valid20 ?_
  refine .next (by kernel_rfl) valid21 ?_
  refine .next (by kernel_rfl) valid22 ?_
  refine .next (by kernel_rfl) valid23 ?_
  refine .next (by kernel_rfl) valid24 ?_
  refine .next (by kernel_rfl) valid25 ?_
  refine .next (by kernel_rfl) valid26 ?_
  refine .next (by kernel_rfl) valid27 ?_
  exact .empty

theorem text28 : RegExpEscapeParts.Spells [part 1,part 2] (span 0) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 1)) (RegExpEscapeParts.Spells.single (part 2)) (by kernel_rfl)
theorem text29 : RegExpEscapeParts.Spells [part 0,part 1,part 2] (span 1) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 0)) text28 (by kernel_rfl)
theorem text30 : RegExpEscapeParts.Spells [part 3,part 4] (span 2) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 3)) (RegExpEscapeParts.Spells.single (part 4)) (by kernel_rfl)
theorem text31 : RegExpEscapeParts.Spells [part 5,part 6] (span 3) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 5)) (RegExpEscapeParts.Spells.single (part 6)) (by kernel_rfl)
theorem text32 : RegExpEscapeParts.Spells [part 3,part 4,part 5,part 6] (span 4) :=
  RegExpEscapeParts.Spells.pair text30 text31 (by kernel_rfl)
theorem text33 : RegExpEscapeParts.Spells [part 0,part 1,part 2,part 3,part 4,part 5,part 6] (span 5) :=
  RegExpEscapeParts.Spells.pair text29 text32 (by kernel_rfl)
theorem text34 : RegExpEscapeParts.Spells [part 8,part 9] (span 6) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 8)) (RegExpEscapeParts.Spells.single (part 9)) (by kernel_rfl)
theorem text35 : RegExpEscapeParts.Spells [part 7,part 8,part 9] (span 7) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 7)) text34 (by kernel_rfl)
theorem text36 : RegExpEscapeParts.Spells [part 10,part 11] (span 8) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 10)) (RegExpEscapeParts.Spells.single (part 11)) (by kernel_rfl)
theorem text37 : RegExpEscapeParts.Spells [part 12,part 13] (span 9) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 12)) (RegExpEscapeParts.Spells.single (part 13)) (by kernel_rfl)
theorem text38 : RegExpEscapeParts.Spells [part 10,part 11,part 12,part 13] (span 10) :=
  RegExpEscapeParts.Spells.pair text36 text37 (by kernel_rfl)
theorem text39 : RegExpEscapeParts.Spells [part 7,part 8,part 9,part 10,part 11,part 12,part 13] (span 11) :=
  RegExpEscapeParts.Spells.pair text35 text38 (by kernel_rfl)
theorem text40 : RegExpEscapeParts.Spells [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13] (span 12) :=
  RegExpEscapeParts.Spells.pair text33 text39 (by kernel_rfl)
theorem text41 : RegExpEscapeParts.Spells [part 15,part 16] (span 13) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 15)) (RegExpEscapeParts.Spells.single (part 16)) (by kernel_rfl)
theorem text42 : RegExpEscapeParts.Spells [part 14,part 15,part 16] (span 14) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 14)) text41 (by kernel_rfl)
theorem text43 : RegExpEscapeParts.Spells [part 17,part 18] (span 15) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 17)) (RegExpEscapeParts.Spells.single (part 18)) (by kernel_rfl)
theorem text44 : RegExpEscapeParts.Spells [part 19,part 20] (span 16) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 19)) (RegExpEscapeParts.Spells.single (part 20)) (by kernel_rfl)
theorem text45 : RegExpEscapeParts.Spells [part 17,part 18,part 19,part 20] (span 17) :=
  RegExpEscapeParts.Spells.pair text43 text44 (by kernel_rfl)
theorem text46 : RegExpEscapeParts.Spells [part 14,part 15,part 16,part 17,part 18,part 19,part 20] (span 18) :=
  RegExpEscapeParts.Spells.pair text42 text45 (by kernel_rfl)
theorem text47 : RegExpEscapeParts.Spells [part 22,part 23] (span 19) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 22)) (RegExpEscapeParts.Spells.single (part 23)) (by kernel_rfl)
theorem text48 : RegExpEscapeParts.Spells [part 21,part 22,part 23] (span 20) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 21)) text47 (by kernel_rfl)
theorem text49 : RegExpEscapeParts.Spells [part 24,part 25] (span 21) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 24)) (RegExpEscapeParts.Spells.single (part 25)) (by kernel_rfl)
theorem text50 : RegExpEscapeParts.Spells [part 26,part 27] (span 22) :=
  RegExpEscapeParts.Spells.pair (RegExpEscapeParts.Spells.single (part 26)) (RegExpEscapeParts.Spells.single (part 27)) (by kernel_rfl)
theorem text51 : RegExpEscapeParts.Spells [part 24,part 25,part 26,part 27] (span 23) :=
  RegExpEscapeParts.Spells.pair text49 text50 (by kernel_rfl)
theorem text52 : RegExpEscapeParts.Spells [part 21,part 22,part 23,part 24,part 25,part 26,part 27] (span 24) :=
  RegExpEscapeParts.Spells.pair text48 text51 (by kernel_rfl)
theorem text53 : RegExpEscapeParts.Spells [part 14,part 15,part 16,part 17,part 18,part 19,part 20,part 21,part 22,part 23,part 24,part 25,part 26,part 27] (span 25) :=
  RegExpEscapeParts.Spells.pair text46 text52 (by kernel_rfl)
theorem wholeText : RegExpEscapeParts.Spells pieces body :=
  RegExpEscapeParts.Spells.pair text40 text53 (by kernel_rfl)

def state0 := RegExpEscapeParts.beginScope
theorem piece0 : RegExpEscapeParts.Prefix state0 (part 0) := ⟨by kernel_rfl,by kernel_rfl⟩
def state1 := state0.advance (part 0).body
theorem piece1 : RegExpEscapeParts.Prefix state1 (part 1) := ⟨by kernel_rfl,by kernel_rfl⟩
def state2 := state1.advance (part 1).body
theorem piece2 : RegExpEscapeParts.Prefix state2 (part 2) := ⟨by kernel_rfl,by kernel_rfl⟩
def state3 := state2.advance (part 2).body
theorem piece3 : RegExpEscapeParts.Prefix state3 (part 3) := ⟨by kernel_rfl,by kernel_rfl⟩
def state4 := state3.advance (part 3).body
theorem piece4 : RegExpEscapeParts.Prefix state4 (part 4) := ⟨by kernel_rfl,by kernel_rfl⟩
def state5 := state4.advance (part 4).body
theorem piece5 : RegExpEscapeParts.Prefix state5 (part 5) := ⟨by kernel_rfl,by kernel_rfl⟩
def state6 := state5.advance (part 5).body
theorem piece6 : RegExpEscapeParts.Prefix state6 (part 6) := ⟨by kernel_rfl,by kernel_rfl⟩
def state7 := state6.advance (part 6).body
theorem piece7 : RegExpEscapeParts.Prefix state7 (part 7) := ⟨by kernel_rfl,by kernel_rfl⟩
def state8 := state7.advance (part 7).body
theorem piece8 : RegExpEscapeParts.Prefix state8 (part 8) := ⟨by kernel_rfl,by kernel_rfl⟩
def state9 := state8.advance (part 8).body
theorem piece9 : RegExpEscapeParts.Prefix state9 (part 9) := ⟨by kernel_rfl,by kernel_rfl⟩
def state10 := state9.advance (part 9).body
theorem piece10 : RegExpEscapeParts.Prefix state10 (part 10) := ⟨by kernel_rfl,by kernel_rfl⟩
def state11 := state10.advance (part 10).body
theorem piece11 : RegExpEscapeParts.Prefix state11 (part 11) := ⟨by kernel_rfl,by kernel_rfl⟩
def state12 := state11.advance (part 11).body
theorem piece12 : RegExpEscapeParts.Prefix state12 (part 12) := ⟨by kernel_rfl,by kernel_rfl⟩
def state13 := state12.advance (part 12).body
theorem piece13 : RegExpEscapeParts.Prefix state13 (part 13) := ⟨by kernel_rfl,by kernel_rfl⟩
def state14 := state13.advance (part 13).body
theorem piece14 : RegExpEscapeParts.Prefix state14 (part 14) := ⟨by kernel_rfl,by kernel_rfl⟩
def state15 := state14.advance (part 14).body
theorem piece15 : RegExpEscapeParts.Prefix state15 (part 15) := ⟨by kernel_rfl,by kernel_rfl⟩
def state16 := state15.advance (part 15).body
theorem piece16 : RegExpEscapeParts.Prefix state16 (part 16) := ⟨by kernel_rfl,by kernel_rfl⟩
def state17 := state16.advance (part 16).body
theorem piece17 : RegExpEscapeParts.Prefix state17 (part 17) := ⟨by kernel_rfl,by kernel_rfl⟩
def state18 := state17.advance (part 17).body
theorem piece18 : RegExpEscapeParts.Prefix state18 (part 18) := ⟨by kernel_rfl,by kernel_rfl⟩
def state19 := state18.advance (part 18).body
theorem piece19 : RegExpEscapeParts.Prefix state19 (part 19) := ⟨by kernel_rfl,by kernel_rfl⟩
def state20 := state19.advance (part 19).body
theorem piece20 : RegExpEscapeParts.Prefix state20 (part 20) := ⟨by kernel_rfl,by kernel_rfl⟩
def state21 := state20.advance (part 20).body
theorem piece21 : RegExpEscapeParts.Prefix state21 (part 21) := ⟨by kernel_rfl,by kernel_rfl⟩
def state22 := state21.advance (part 21).body
theorem piece22 : RegExpEscapeParts.Prefix state22 (part 22) := ⟨by kernel_rfl,by kernel_rfl⟩
def state23 := state22.advance (part 22).body
theorem piece23 : RegExpEscapeParts.Prefix state23 (part 23) := ⟨by kernel_rfl,by kernel_rfl⟩
def state24 := state23.advance (part 23).body
theorem piece24 : RegExpEscapeParts.Prefix state24 (part 24) := ⟨by kernel_rfl,by kernel_rfl⟩
def state25 := state24.advance (part 24).body
theorem piece25 : RegExpEscapeParts.Prefix state25 (part 25) := ⟨by kernel_rfl,by kernel_rfl⟩
def state26 := state25.advance (part 25).body
theorem piece26 : RegExpEscapeParts.Prefix state26 (part 26) := ⟨by kernel_rfl,by kernel_rfl⟩
def state27 := state26.advance (part 26).body
theorem piece27 : RegExpEscapeParts.Prefix state27 (part 27) := ⟨by kernel_rfl,by kernel_rfl⟩

theorem parsed : RegExpEscapeParts.Parsed RegExpEscapeParts.beginScope pieces := by
  refine .next piece0 ?_
  refine .next piece1 ?_
  refine .next piece2 ?_
  refine .next piece3 ?_
  refine .next piece4 ?_
  refine .next piece5 ?_
  refine .next piece6 ?_
  refine .next piece7 ?_
  refine .next piece8 ?_
  refine .next piece9 ?_
  refine .next piece10 ?_
  refine .next piece11 ?_
  refine .next piece12 ?_
  refine .next piece13 ?_
  refine .next piece14 ?_
  refine .next piece15 ?_
  refine .next piece16 ?_
  refine .next piece17 ?_
  refine .next piece18 ?_
  refine .next piece19 ?_
  refine .next piece20 ?_
  refine .next piece21 ?_
  refine .next piece22 ?_
  refine .next piece23 ?_
  refine .next piece24 ?_
  refine .next piece25 ?_
  refine .next piece26 ?_
  refine .next piece27 ?_
  exact .done (by kernel_rfl)

theorem proved : ∀ strict, RegExpEscapeParts.Pass strict (script strict raw) :=
  fun strict => RegExpEscapeParts.pass_join (strict := strict) bind comment wholeText chain parsed

theorem composed : ∀ strict, RegExpEscape.EscapeFlow.PartsPass strict (script strict raw) :=
  fun mode => RegExpEscape.EscapeFlow.parts_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
