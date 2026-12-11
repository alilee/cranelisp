(deftype Shade Red (Tint [:primitives/Int v]))
(deftype Named [:primitives/String label :primitives/Int n])
(deftype Boxed [:Named child])
