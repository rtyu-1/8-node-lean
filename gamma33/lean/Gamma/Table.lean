import Gamma.Reader
namespace PaperTools.Net.Gamma
noncomputable section
set_option maxRecDepth 65536
set_option Elab.async false
noncomputable def cuts0 : Array CutMask := by gammaData 0 1 10
theorem cuts0_ok : cutTableOK metric cuts0 = true := by decide +kernel
noncomputable def cuts1 : Array CutMask := by gammaData 0 11 10
theorem cuts1_ok : cutTableOK metric cuts1 = true := by decide +kernel
noncomputable def cuts2 : Array CutMask := by gammaData 0 21 10
theorem cuts2_ok : cutTableOK metric cuts2 = true := by decide +kernel
noncomputable def cuts3 : Array CutMask := by gammaData 0 31 10
theorem cuts3_ok : cutTableOK metric cuts3 = true := by decide +kernel
noncomputable def cuts4 : Array CutMask := by gammaData 0 41 10
theorem cuts4_ok : cutTableOK metric cuts4 = true := by decide +kernel
noncomputable def cuts5 : Array CutMask := by gammaData 0 51 10
theorem cuts5_ok : cutTableOK metric cuts5 = true := by decide +kernel
noncomputable def cuts6 : Array CutMask := by gammaData 0 61 10
theorem cuts6_ok : cutTableOK metric cuts6 = true := by decide +kernel
noncomputable def cuts7 : Array CutMask := by gammaData 0 71 10
theorem cuts7_ok : cutTableOK metric cuts7 = true := by decide +kernel
noncomputable def cuts8 : Array CutMask := by gammaData 0 81 10
theorem cuts8_ok : cutTableOK metric cuts8 = true := by decide +kernel
noncomputable def cuts9 : Array CutMask := by gammaData 0 91 10
theorem cuts9_ok : cutTableOK metric cuts9 = true := by decide +kernel
noncomputable def cuts10 : Array CutMask := by gammaData 0 101 10
theorem cuts10_ok : cutTableOK metric cuts10 = true := by decide +kernel
noncomputable def cuts11 : Array CutMask := by gammaData 0 111 10
theorem cuts11_ok : cutTableOK metric cuts11 = true := by decide +kernel
noncomputable def cuts12 : Array CutMask := by gammaData 0 121 10
theorem cuts12_ok : cutTableOK metric cuts12 = true := by decide +kernel
noncomputable def cuts13 : Array CutMask := by gammaData 0 131 10
theorem cuts13_ok : cutTableOK metric cuts13 = true := by decide +kernel
noncomputable def cuts14 : Array CutMask := by gammaData 0 141 10
theorem cuts14_ok : cutTableOK metric cuts14 = true := by decide +kernel
noncomputable def cuts15 : Array CutMask := by gammaData 0 151 10
theorem cuts15_ok : cutTableOK metric cuts15 = true := by decide +kernel
noncomputable def cuts : Array CutMask := ((((cuts0 ++ cuts1) ++ (cuts2 ++ cuts3)) ++ ((cuts4 ++ cuts5) ++ (cuts6 ++ cuts7))) ++ (((cuts8 ++ cuts9) ++ (cuts10 ++ cuts11)) ++ ((cuts12 ++ cuts13) ++ (cuts14 ++ cuts15))))
theorem cuts_ok : cutTableOK metric cuts = true :=
  (appendCuts _ _ (appendCuts _ _ (appendCuts _ _ (appendCuts _ _ cuts0_ok cuts1_ok) (appendCuts _ _ cuts2_ok cuts3_ok)) (appendCuts _ _ (appendCuts _ _ cuts4_ok cuts5_ok) (appendCuts _ _ cuts6_ok cuts7_ok))) (appendCuts _ _ (appendCuts _ _ (appendCuts _ _ cuts8_ok cuts9_ok) (appendCuts _ _ cuts10_ok cuts11_ok)) (appendCuts _ _ (appendCuts _ _ cuts12_ok cuts13_ok) (appendCuts _ _ cuts14_ok cuts15_ok))))
noncomputable def autos0 : Perms := by gammaData 1 161 4
theorem autos0_ok : permOK metric autos0 = true := by decide +kernel
noncomputable def autos1 : Perms := by gammaData 1 165 4
theorem autos1_ok : permOK metric autos1 = true := by decide +kernel
noncomputable def autos2 : Perms := by gammaData 1 169 4
theorem autos2_ok : permOK metric autos2 = true := by decide +kernel
noncomputable def autos3 : Perms := by gammaData 1 173 4
theorem autos3_ok : permOK metric autos3 = true := by decide +kernel
noncomputable def autos4 : Perms := by gammaData 1 177 4
theorem autos4_ok : permOK metric autos4 = true := by decide +kernel
noncomputable def autos5 : Perms := by gammaData 1 181 4
theorem autos5_ok : permOK metric autos5 = true := by decide +kernel
noncomputable def autos6 : Perms := by gammaData 1 185 4
theorem autos6_ok : permOK metric autos6 = true := by decide +kernel
noncomputable def autos7 : Perms := by gammaData 1 189 4
theorem autos7_ok : permOK metric autos7 = true := by decide +kernel
noncomputable def autos8 : Perms := by gammaData 1 193 4
theorem autos8_ok : permOK metric autos8 = true := by decide +kernel
noncomputable def autos9 : Perms := by gammaData 1 197 4
theorem autos9_ok : permOK metric autos9 = true := by decide +kernel
noncomputable def autos10 : Perms := by gammaData 1 201 4
theorem autos10_ok : permOK metric autos10 = true := by decide +kernel
noncomputable def autos11 : Perms := by gammaData 1 205 4
theorem autos11_ok : permOK metric autos11 = true := by decide +kernel
noncomputable def autos : Perms := ((((autos0 ++ autos1) ++ (autos2 ++ autos3)) ++ ((autos4 ++ autos5) ++ (autos6 ++ autos7))) ++ ((autos8 ++ autos9) ++ (autos10 ++ autos11)))
theorem autos_ok : permOK metric autos = true :=
  (appendPerms _ _ (appendPerms _ _ (appendPerms _ _ (appendPerms _ _ autos0_ok autos1_ok) (appendPerms _ _ autos2_ok autos3_ok)) (appendPerms _ _ (appendPerms _ _ autos4_ok autos5_ok) (appendPerms _ _ autos6_ok autos7_ok))) (appendPerms _ _ (appendPerms _ _ autos8_ok autos9_ok) (appendPerms _ _ autos10_ok autos11_ok)))
end
end PaperTools.Net.Gamma
