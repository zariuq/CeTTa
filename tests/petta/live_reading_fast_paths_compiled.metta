; The live reading (P-DEF-4) on the compiled route (CETTA_TCALC_EVAL), which
; compiles a definition a bare call reaches and keeps it across edits that
; touch none of the heads it read: here each edit touches one, so the next
; call reaches the program as it is.  The answers agree on every route.

; A definition installed, a type assignment installed, a callee replaced.
(= (wait18 $n) (if (== $n 0) (Box (late18 0)) (wait18 (- $n 1))))
!(wait18 30)
!(add-atom &self (= (late18 $x) (Got $x)))
!(wait18 30)
(= (hold19 $x) (Held $x))
(= (wait19 $n) (if (== $n 0) (hold19 (+ 1 2)) (wait19 (- $n 1))))
!(wait19 30)
!(add-atom &self (: hold19 (-> Atom Atom)))
!(wait19 30)
(= (step20 $x) (+ $x 1))
(= (count20 $n $acc) (if (== $n 0) $acc (count20 (- $n 1) (step20 $acc))))
!(count20 30 0)
!(remove-atom &self (= (step20 $x) (+ $x 1)))
!(add-atom &self (= (step20 $x) (+ $x 10)))
!(count20 30 0)

; Clauses of a callable head added and removed; one head's last clause
; removed while another gains its first.
(= (key21 1) a)
(= (wait21 $n) (if (== $n 0) (key21 1) (wait21 (- $n 1))))
!(collapse (wait21 30))
!(add-atom &self (= (key21 1) b))
!(collapse (wait21 30))
!(remove-atom &self (= (key21 1) a))
!(collapse (wait21 30))
(= (wait22 $n) (if (== $n 0) (Pair (ha22) (hb22)) (wait22 (- $n 1))))
(= (ha22) x)
!(wait22 20)
!(remove-atom &self (= (ha22) x))
!(add-atom &self (= (hb22) y))
!(wait22 20)

; A body is walked however many fields it has.
(= (deep27) 7)
(= (wide27) (L 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125 126 127 128 129 130 131 132 133 134 135 136 137 138 139 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 157 158 159 160 161 162 163 164 165 166 167 168 169 170 171 172 173 174 175 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191 192 193 194 195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 213 214 215 216 217 218 219 220 221 222 223 224 225 226 227 228 229 230 231 232 233 234 235 236 237 238 239 240 241 242 243 244 245 246 247 248 249 250 251 252 253 254 255 256 257 258 259 (deep27)))
!(wide27)
